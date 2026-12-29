import Cone
/- AI generated. No human review. -/
namespace Protect
variable {T : Table} {s : List Wire} {f : Word → Bool}

theorem exact_support (p : T.C ⊆ s) (h : s.length ≤ T.C.length) : s ⊆ T.C := by
  intro i hi
  apply Classical.byContradiction
  intro no
  have nd : (i::T.C).Nodup := List.nodup_cons.mpr ⟨no,T.unique⟩
  have sub : i::T.C ⊆ s := by
    intro j hj
    rcases List.mem_cons.mp hj with e|k
    · exact e ▸ hi
    exact p k
  have := size_le nd sub
  rw [List.length_cons] at this
  omega

/-- The singleton test can be evaluated even for an unrequired vertex. -/
def Active (T : Table) (f : Word → Bool) (i : Wire) : Prop :=
  i ∈ T.C ∧ f (one T.r i (!(sign T.r i))) = sign T.r i

theorem active_event (z : Trace T.r s f) (sub : T.C ⊆ s)
    {i : Wire} (a : Active T f i) :
    z.fire (one T.r i (!(sign T.r i))) (z.time i) ∧ z.side (z.time i) = sign T.r i := by
  let x := one T.r i (!(sign T.r i))
  have lt := z.bound i (sub a.1)
  have other (t) (ht : t < z.depth) (ne : t ≠ z.time i) : ¬z.fire x t := by
    apply mt (z.depends x (base T.r (!(sign T.r i))) t ?_).mp (z.quiet _ _ ht)
    intro j _ eq
    have ji : j ≠ i := by rintro rfl; exact ne eq.symm
    simp [x,one,ji]
  have hit : z.fire x (z.time i) := by
    apply Classical.byContradiction
    intro no
    have q := z.none x (fun t ht => by
      by_cases e : t = z.time i
      · subst t; exact no
      exact other _ ht e)
    have ir := (T.vert i a.1).1
    have eq : sign T.r i = !(sign T.r i) := by
      calc
        _ = f x := a.2.symm
        _ = x T.r := q
        _ = _ := by simp [x,one,Ne.symm ir,base]
    cases v : sign T.r i <;> simp [v] at eq
  exact ⟨hit,(z.first x _ lt hit
    (fun t l => other t (Nat.lt_trans l lt) (Nat.ne_of_lt l))).symm.trans a.2⟩

theorem arc_order (z : Trace T.r s f) (p : Pass T f) (sub : T.C ⊆ s)
    (back : s ⊆ T.C) (i j : Wire) (edge : T.E i j) (a : Active T f i) :
    j ∈ T.C ∧ ((Active T f j ∧ z.time j < z.time i) ∨
      (¬Active T f j ∧ z.time j = z.time i)) := by
  have signs := (T.ends i j edge).2.2.2.2
  have inv : (!(sign T.r i)) = sign T.r j := by
    cases l : sign T.r i <;> cases r : sign T.r j <;> simp_all
  let x := two T.r i j (!(sign T.r i))
  have fx : f x = !(sign T.r i) := p.2.2 i j edge
  have li := z.bound _ (sub a.1)
  obtain ⟨hit,side⟩ := active_event z sub a
  have diff : f x ≠ z.side (z.time i) := by
    rw [fx,side,inv]; exact Ne.symm signs
  have changed (t) (h : ∀ w ∈ s, z.time w = t → w ≠ j) :
      z.fire x t ↔ z.fire (one T.r i (!(sign T.r i))) t := by
    apply z.depends
    intro w hw e
    simp [x,two,h w hw e]
  have prev (t) (ht : t < z.time i) (ev : z.fire x t) : j ∈ s ∧ z.time j = t := by
    apply Classical.byContradiction
    intro bad
    apply z.quiet (!(sign T.r i)) t (Nat.lt_trans ht li)
    apply (z.depends x _ t ?_).mp ev
    intro w hw e
    have wi : w ≠ i := by rintro rfl; exact Nat.ne_of_lt ht e.symm
    have wj : w ≠ j := by rintro rfl; exact bad ⟨hw,e⟩
    simp [x,two,one,wi,wj]
  by_cases same : j ∈ s ∧ z.time j = z.time i
  · refine ⟨back same.1,.inr ⟨?_,same.2⟩⟩
    intro aj
    have u := (active_event z sub aj).2
    rw [same.2,side] at u
    exact signs u
  have hitx : z.fire x (z.time i) := by
    apply (changed _ ?_).mpr hit
    rintro w hw e rfl
    exact same ⟨hw,e⟩
  have prior : ∃ t, t < z.time i ∧ z.fire x t := by
    apply Classical.byContradiction
    intro no
    exact diff (z.first x _ li hitx (fun t ht e => no ⟨t,ht,e⟩))
  obtain ⟨t,lt,evt⟩ := prior
  obtain ⟨js,rfl⟩ := prev t lt evt
  have lj := z.bound _ js
  have first (u) (hu : u < z.time j) : ¬z.fire x u :=
    fun e => Nat.ne_of_lt hu (prev u (Nat.lt_trans hu lt) e).2.symm
  have sj : z.side (z.time j) = sign T.r j :=
    (z.first x _ lj evt first).symm.trans (fx.trans inv)
  refine ⟨back js,.inl ⟨⟨back js,?_⟩,lt⟩⟩
  let y := one T.r j (!(sign T.r j))
  have eq (u) (hu : u ≤ z.time j) : z.fire x u ↔ z.fire y u := by
    apply z.depends
    intro w hw e
    have wi : w ≠ i := by rintro rfl; omega
    have wr : w ≠ T.r := (T.vert w (back hw)).1
    simp [x,y,two,one,base,wi,wr]
  exact (z.first y _ lj ((eq _ (Nat.le_refl _)).mp evt)
    (fun u hu h => first u hu ((eq _ (Nat.le_of_lt hu)).mpr h))).trans sj

theorem necessary {gs : Net} (p : Works T gs) (h : gs.length ≤ T.C.length) :
    Nonempty (Order T) := by
  obtain ⟨s,c⟩ := cone T.r gs p.1
  have sub := forced p.2 c.uses
  have len := size_le T.unique sub
  have le := c.cost
  have back := exact_support sub (Nat.le_trans le h)
  obtain ⟨z⟩ := c.trace (by omega)
  exact ⟨⟨z.depth,z.time,Active T (fun x => run gs x T.r),z.side,
    fun i m => z.bound i (sub m),fun i m => ⟨(T.cover i).mpr (.inl m),p.2.2.1 i m⟩,
    fun _ a => a.1,fun _ a => (active_event z sub a).2,
    arc_order z p.2 sub back⟩⟩

#print axioms necessary
end Protect
