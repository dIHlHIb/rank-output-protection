import Blocks
/- AI generated. No human review. Compile an order to ascending gates. -/
namespace Protect
namespace Order
variable {T : Table} (o : Order T)

theorem local_fire (t : Nat) (x y : Word)
    (e : ∀ i ∈ T.C, o.time i = t → x i = y i) : o.Fires t x ↔ o.Fires t y := by
  have aux (u : List Wire) (d : Bool) (h : ∀ i ∈ u, i ∈ T.C ∧ o.time i = t) :
      Hit d u x ↔ Hit d u y := by
    constructor
    · rintro ⟨i,hi,v⟩
      exact ⟨i,hi,(e i (h i hi).1 (h i hi).2).symm.trans v⟩
    rintro ⟨i,hi,v⟩
    exact ⟨i,hi,(e i (h i hi).1 (h i hi).2).trans v⟩
  unfold Fires Fire
  rw [aux (o.group t) (o.side t) (fun _ h =>
      ⟨(o.group_iff.mp h).1,(o.group_iff.mp h).2.1⟩),
    aux (o.guards t) (!(o.side t)) (fun _ h =>
      ⟨(o.guards_iff.mp h).1,(o.guards_iff.mp h).2.1⟩)]

theorem compile (m : Nat) :
    ∃ a : Net, legal T.n a ∧ a.length = (o.used m).length ∧
      (∀ x, (∀ t, t < m → ¬o.Fires t x) → run a x T.r = x T.r) ∧
      (∀ x t, t < m → o.Fires t x → (∀ u, u < t → ¬o.Fires u x) →
        run a x T.r = o.side t) := by
  induction m with
  | zero => exact ⟨[],by simp [legal],by unfold used; induction T.C with
      | nil => rfl
      | cons i l ih => simpa using ih,fun _ _ => rfl,by simp⟩
  | succ m ih =>
    obtain ⟨a,ok,len,off,yes,no⟩ := o.has_block m
    obtain ⟨b,ok',len',none,first⟩ := ih
    have same (x : Word) (t : Nat) (ht : t < m) :
        o.Fires t x ↔ o.Fires t (run a x) := by
      apply o.local_fire
      intro i hi eq
      exact (off x i (T.vert i hi).1 (.inr (by omega))).symm
    refine ⟨a ++ b,legal_cat ok ok',by rw [List.length_append,len,len',o.count],?_,?_⟩
    · intro x h
      rw [run_cat]
      exact (none _ (fun t l p => h t (by omega) ((same x t l).mpr p))).trans
        (no x (h _ (by omega)))
    intro x t l hit before
    rw [run_cat]
    by_cases eq : t = m
    · subst t
      exact (none _ (fun u lt h => before u lt ((same x u lt).mpr h))).trans (yes x hit)
    have lt : t < m := by omega
    exact first _ t lt ((same x t lt).mp hit)
      (fun u u' h => before u u' ((same x u (by omega)).mpr h))

theorem idle {t i : Nat} (m : i ∈ o.group t) (c : Bool) : base T.r c i ≠ o.side t := by
  obtain ⟨ir,h⟩ := o.rightSide t i m
  simp [base,ir,h]

theorem fires_one (i : Wire) (ai : o.active i) (c : Bool) (t : Nat) :
    o.Fires t (one T.r i c) ↔ t = o.time i := by
  constructor
  · rintro ⟨⟨w,m,h⟩,_⟩
    by_cases e : w = i
    · subst w; exact (o.group_iff.mp m).2.1.symm
    exact False.elim (o.idle m c (by simpa [one,e] using h))
  intro e
  subst t
  refine ⟨⟨i,o.group_iff.mpr ⟨o.inside i ai,rfl,ai⟩,by simp [one,o.uniform i ai]⟩,?_⟩
  rintro ⟨w,m,h⟩
  obtain ⟨wr,v⟩ := o.guardSide _ w m
  have wi : w ≠ i := by rintro rfl; exact (o.guards_iff.mp m).2.2 ai
  simp [one,wi,base,wr,v] at h

theorem source_blocked (i j : Wire) (edge : T.E i j)
    (c : Bool) (t : Nat) (hit : o.Fires t (two T.r i j c)) :
    (o.active j ∧ o.time j = t) ∨ (o.active i ∧ o.active j ∧ o.time j < t) := by
  obtain ⟨⟨w,m,h⟩,no⟩ := hit
  obtain ⟨_,tw,aw⟩ := o.group_iff.mp m
  by_cases wj : w = j
  · subst w; exact .inl ⟨aw,tw⟩
  by_cases wi : w = i
  · subst w
    obtain ⟨mj,yes|bad⟩ := o.arc i j edge aw
    · exact .inr ⟨aw,yes.1,tw ▸ yes.2⟩
    have g := o.guards_iff.mpr ⟨mj,bad.2.trans tw,bad.1⟩
    exact False.elim (no ⟨j,g,by simp [two,(o.guardSide t j g).2]⟩)
  exact False.elim (o.idle m c (by simpa [two,wj,one,wi] using h))

theorem target_writes (i j : Wire) (e : T.E i j) (ai : o.active i) (aj : o.active j) (c : Bool) :
    o.Fires (o.time j) (two T.r i j c) := by
  have diff : i ∈ T.C → o.time i ≠ o.time j := by
    intro _ eq
    have si := (T.ends i j e).2.2.2.2
    have h := o.uniform _ ai
    rw [eq,o.uniform _ aj] at h
    exact si h.symm
  apply (o.local_fire _ _ (one T.r j c) ?_).mpr ((o.fires_one j aj c _).mpr rfl)
  intro w m h
  have wi : w ≠ i := by rintro rfl; exact diff m h
  simp [two,one,wi]

theorem sufficient (o : Order T) : ∃ a, Works T a ∧ a.length = T.C.length := by
  obtain ⟨a,ok,len,none,first⟩ := o.compile o.depth
  have all : o.used o.depth = T.C := by
    apply List.filter_eq_self.mpr
    intro i hi; exact decide_eq_true (o.bounded i hi)
  refine ⟨a,⟨ok,?_,?_,?_⟩,len.trans (congrArg List.length all)⟩
  · intro c
    exact (none _ (by
      rintro t _ ⟨⟨i,m,h⟩,_⟩
      exact o.idle m c h)).trans (by simp [base])
  · intro i ai
    have active := o.mandatory i ai
    exact (first _ _ (o.bounded i (o.inside i active))
      ((o.fires_one i active _ _).mpr rfl)
      (fun u hu h => Nat.ne_of_lt hu ((o.fires_one i active _ u).mp h))).trans (o.uniform i active)
  intro i j e
  let c := !(sign T.r i)
  let x := two T.r i j c
  have ⟨ir,_,jr,_,diff⟩ := T.ends i j e
  by_cases h : ∃ t, o.Fires t x
  · obtain ⟨t,hit⟩ := h
    have write : o.active j ∧ o.Fires (o.time j) x := by
      rcases o.source_blocked i j e c t hit with ⟨aj,eq⟩|⟨ai,aj,_⟩
      · exact ⟨aj,by rw [eq]; exact hit⟩
      exact ⟨aj,o.target_writes i j e ai aj c⟩
    have earliest (u) (lt : u < o.time j) : ¬o.Fires u x := by
      intro fired
      rcases o.source_blocked i j e c u fired with ⟨_,eq⟩|⟨_,_,le⟩ <;> omega
    have inv : sign T.r j = c := by
      unfold c
      cases p : sign T.r i <;> cases q : sign T.r j <;> simp_all
    exact (first x _ (o.bounded j (o.inside _ write.1)) write.2 earliest).trans
      ((o.uniform _ write.1).trans inv)
  exact (none x (fun t _ q => h ⟨t,q⟩)).trans
    (by simp [x,two,one,Ne.symm ir,Ne.symm jr,base,c])

#print axioms sufficient
end Order
end Protect
