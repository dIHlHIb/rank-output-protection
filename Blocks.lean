import Reduce
/- AI generated. No human review. A comparison block for each time. -/
namespace Protect
variable {T : Table}

theorem change_centre {i r : Nat} (ir : i ≠ r) (x : Word) :
    cmp (pair r i) x r = if x i = sign r i then sign r i else x r := by
  by_cases h : r < i
  · cases e : x i <;> simp [cmp,pair,h,sign,e,Nat.not_lt_of_ge (Nat.le_of_lt h)]
  have l := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) ir
  cases e : x i <;> simp [cmp,pair,h,sign,e,l,Ne.symm ir]

theorem block {d : Bool} {r n : Nat} {u v : List Nat} (rn : r < n)
    (hu : Bounded n u) (hv : Bounded n v) (l : OnSide r d u) (h : OnSide r (!d) v)
    (nd : u.Nodup) (nd' : v.Nodup) (ne : u = [] → v = []) :
    ∃ a : Net, legal n a ∧ a.length = u.length + v.length ∧
      (∀ x k, k ≠ r → k ∉ u → k ∉ v → run a x k = x k) ∧
      (∀ x, Fire d u v x → run a x r = d) ∧ (∀ x, ¬ Fire d u v x → run a x r = x r) := by
  by_cases z : u = []
  · have w := ne z
    subst u; subst v
    exact ⟨[],by simp [legal],rfl,fun _ _ _ _ _ => rfl,by simp [Fire,Hit],fun _ _ => rfl⟩
  obtain ⟨a,i,mi,ok,len,off,res⟩ := prepare hu hv l h nd nd' z
  obtain ⟨ir,si⟩ := l i mi
  have quiet (x : Word) : run a x r = x r := by
    apply off
    intro t
    rcases List.mem_append.mp t with q|q
    · exact (l r q).1 rfl
    exact (h r q).1 rfl
  refine ⟨a ++ [pair r i],legal_cat ok (single_ok rn (hu i mi) ir.symm),
    by simpa using len,?_,?_,?_⟩
  · intro x k kr ku kv
    have ki : k ≠ i := fun eq => ku (eq.symm ▸ mi)
    rw [run_cat]
    exact (pair_else (run a x) kr ki).trans (off x k (by simp [ku,kv]))
  · intro x hit
    rw [run_cat]
    change cmp (pair r i) (run a x) r = d
    rw [change_centre ir,si,if_pos ((res x).mpr hit)]
  intro x no
  rw [run_cat]
  change cmp (pair r i) (run a x) r = x r
  rw [change_centre ir,si,if_neg (mt (res x).mp no),quiet]

namespace Order
open Classical

noncomputable def group (o : Order T) (t : Nat) :=
  T.C.filter (fun i => decide (o.time i = t ∧ o.active i))
noncomputable def guards (o : Order T) (t : Nat) :=
  T.C.filter (fun i => decide (o.time i = t ∧ ¬o.active i))
def Fires (o : Order T) (t : Nat) := Fire (o.side t) (o.group t) (o.guards t)
def used (o : Order T) (t : Nat) :=
  T.C.filter (fun i => decide (o.time i < t))

variable (o : Order T)

theorem group_iff {i t} :
    i ∈ o.group t ↔ i ∈ T.C ∧ o.time i = t ∧ o.active i := by simp [group]
theorem guards_iff {i t} :
    i ∈ o.guards t ↔ i ∈ T.C ∧ o.time i = t ∧ ¬o.active i := by simp [guards]

theorem predecessor {j} (hj : j ∈ T.C) (no : ¬o.active j) :
    ∃ i, i ∈ o.group (o.time j) ∧ T.E i j := by
  rcases (T.cover j).mp hj with h | ⟨i,m,e⟩
  · exact False.elim (no (o.mandatory _ h))
  have ai := o.mandatory i m
  have eq := ((o.arc i j e ai).2.resolve_left (fun x => no x.1)).2
  exact ⟨i,o.group_iff.mpr ⟨o.inside _ ai,eq.symm,ai⟩,e⟩

theorem rightSide (t) : OnSide T.r (o.side t) (o.group t) := by
  intro i hi
  obtain ⟨m,rfl,a⟩ := o.group_iff.mp hi
  exact ⟨(T.vert _ m).1,(o.uniform _ a).symm⟩

theorem guardSide (t) : OnSide T.r (!(o.side t)) (o.guards t) := by
  intro j hj
  obtain ⟨m,rfl,no⟩ := o.guards_iff.mp hj
  obtain ⟨i,hi,e⟩ := o.predecessor m no
  have neq := (T.ends i j e).2.2.2.2
  rw [(o.rightSide _ i hi).2] at neq
  refine ⟨(T.vert _ m).1,?_⟩
  cases d : o.side (o.time j) <;> cases b : sign T.r j <;> simp_all

theorem has_block (t) :
    ∃ a : Net, legal T.n a ∧ a.length = (o.group t).length + (o.guards t).length ∧
      (∀ x k, k ≠ T.r → (k ∉ T.C ∨ o.time k ≠ t) → run a x k = x k) ∧
      (∀ x, o.Fires t x → run a x T.r = o.side t) ∧
      (∀ x, ¬ o.Fires t x → run a x T.r = x T.r) := by
  have hu : Bounded T.n (o.group t) := fun _ m => (T.vert _ (o.group_iff.mp m).1).2
  have hv : Bounded T.n (o.guards t) := fun _ m => (T.vert _ (o.guards_iff.mp m).1).2
  have empty (h : o.group t = []) : o.guards t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j m
    obtain ⟨q,e,no⟩ := o.guards_iff.mp m
    obtain ⟨i,hi,_⟩ := o.predecessor q no
    simp [e,h] at hi
  have nd : (o.group t).Nodup := T.unique.filter _
  have ng : (o.guards t).Nodup := T.unique.filter _
  obtain ⟨a,ok,size,off,yes,no⟩ :=
    block T.centre hu hv (o.rightSide t) (o.guardSide t) nd ng empty
  refine ⟨a,ok,size,?_,yes,no⟩
  intro x k kr e
  apply off x k kr
  · rw [o.group_iff]; exact fun p => e.elim (fun h => h p.1) (fun h => h p.2.1)
  rw [o.guards_iff]; exact fun p => e.elim (fun h => h p.1) (fun h => h p.2.1)

theorem count (t) :
    (o.used (t+1)).length = (o.group t).length + (o.guards t).length + (o.used t).length := by
  unfold used group guards
  generalize T.C = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp at ih
    by_cases lt : o.time i < t
    · simp [lt,Nat.ne_of_lt lt,Nat.lt_succ_of_lt lt]; omega
    by_cases eq : o.time i = t
    · by_cases a : o.active i <;> simp [eq,a] <;> omega
    have h : ¬o.time i < t+1 := by omega
    simp [lt,h,eq,ih]

end Order
end Protect
