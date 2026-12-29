import Exact
/- AI generated. No human review.
   Both critical weights after an arbitrary swap, in test-table coordinates. -/
namespace Protect

theorem twoCycle {T : Table} {i j : Wire} (ai : T.A i) (aj : T.A j)
    (p : T.E i j) (q : T.E j i) : ¬Nonempty (Order T) := by
  rintro ⟨o⟩
  have a := o.mandatory i ai
  have b := o.mandatory j aj
  have l := ((o.arc i j p a).2.resolve_right (fun h => h.1 b)).2
  have u := ((o.arc j i q b).2.resolve_right (fun h => h.1 a)).2
  exact Nat.lt_asymm l u

def fullTable (n r : Nat) (rn : r < n) : Table where
  n := n
  r := r
  A := fun i => i ≠ r ∧ i < n
  E := fun i j => i ≠ r ∧ i < n ∧ j ≠ r ∧ j < n ∧ sign r i ≠ sign r j
  C := (List.range n).erase r
  centre := rn
  vert := by
    intro i h
    exact (List.nodup_range.mem_erase_iff.mp h).imp_right List.mem_range.mp
  ends := fun _ _ h => h
  cover := by
    intro i
    rw [List.nodup_range.mem_erase_iff,List.mem_range]
    constructor
    · exact Or.inl
    rintro (h | ⟨_,_,_,_,a,b,_⟩)
    · exact h
    exact ⟨a,b⟩
  unique := List.Nodup.erase _ List.nodup_range

theorem interior (n r : Nat) (lo : 0 < r) (hi : r+1 < n) :
    Optimal (fullTable n r (by omega)) n := by
  let T := fullTable n r (by omega)
  have a : T.A 0 := ⟨Nat.ne_of_lt lo,by change 0 < n; omega⟩
  have b : T.A (r+1) := ⟨Nat.ne_of_gt (Nat.lt_succ_self r),hi⟩
  have diff : sign r 0 ≠ sign r (r+1) := by simp [sign,lo]
  have p : T.E 0 (r+1) := ⟨a.1,a.2,b.1,b.2,diff⟩
  have q : T.E (r+1) 0 := ⟨b.1,b.2,a.1,a.2,diff.symm⟩
  have size : T.C.length + 1 = n := by
    change ((List.range n).erase r).length + 1 = n
    have m : r ∈ List.range n := List.mem_range.mpr (by omega)
    rw [List.length_erase_of_mem m,List.length_range]
    omega
  have h := (exactCost T).2 (twoCycle a b p q)
  rw [size] at h
  exact h

#print axioms interior
end Protect
