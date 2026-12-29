import Reduce
/- AI generated. No human review. Semantic proof of the one-extra-gate bound. -/
namespace Protect
namespace Table
open Classical
variable (T : Table)

noncomputable def group (d : Bool) :=
  T.C.filter (fun i => decide (sign T.r i = d ∧ T.A i))
noncomputable def guards (d : Bool) :=
  T.C.filter (fun i => decide (sign T.r i = (!d) ∧ ¬T.A i))

def Fires (d : Bool) := Fire d (T.group d) (T.guards d)
noncomputable def signal (d : Bool) (x : Word) := if T.Fires d x then d else !d

theorem group_iff {d i} : i ∈ T.group d ↔ sign T.r i = d ∧ T.A i := by
  simp only [group,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(T.cover _).mpr (.inl h.2),h⟩⟩

theorem guards_iff {d i} :
    i ∈ T.guards d ↔ i ∈ T.C ∧ sign T.r i = (!d) ∧ ¬T.A i := by simp [guards]

theorem forced_mem {i} (h : T.A i) : i ∈ T.C := (T.cover i).mpr (.inl h)

theorem count_groups :
    (T.group true).length + (T.guards true).length +
    ((T.group false).length + (T.guards false).length) = T.C.length := by
  unfold group guards
  generalize T.C = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp at ih
    cases h : sign T.r i <;> by_cases a : T.A i <;> simp [h,a] <;> omega

theorem nonempty (bad : ¬Nonempty (Order T)) (d : Bool) : T.group d ≠ [] := by
  intro z
  have no (i) (a : T.A i) : sign T.r i ≠ d := by
    intro e
    have m := T.group_iff.mpr ⟨e,a⟩
    simp [z] at m
  apply bad
  refine ⟨⟨1,fun _ => 0,T.A,fun _ => !d,fun _ _ => Nat.zero_lt_one,
    fun _ a => a,fun _ a => T.forced_mem a,?_,?_⟩⟩
  · intro i ai
    have v := no i ai
    cases p : sign T.r i <;> cases d <;> simp_all
  intro i j e ai
  refine ⟨(T.cover _).mpr (.inr ⟨i,ai,e⟩),.inr ⟨?_,rfl⟩⟩
  intro aj
  have a := no i ai
  have b := no j aj
  have c := (T.ends _ _ e).2.2.2.2
  cases p : sign T.r i <;> cases q : sign T.r j <;> cases d <;> simp_all

theorem count_one (d : Bool) (x : Word) :
    T.signal d x = d ↔ T.Fires d x := by
  unfold signal
  split
  · simp_all
  rename_i h
  cases d <;> simp [h]

theorem fires_iff (x : Word) (d : Bool) :
    T.Fires d x ↔
      (∃ i, T.A i ∧ sign T.r i = d ∧ x i = sign T.r i) ∧
      (∀ j ∈ T.C, ¬T.A j → x j = sign T.r j → sign T.r j = d) := by
  constructor
  · rintro ⟨⟨i,m,v⟩,no⟩
    obtain ⟨e,a⟩ := T.group_iff.mp m
    refine ⟨⟨i,a,e,v.trans e.symm⟩,?_⟩
    intro j hj aj y
    by_cases b : sign T.r j = d
    · exact b
    have u : sign T.r j = (!d) := by cases s : sign T.r j <;> cases d <;> simp_all
    exact False.elim (no ⟨j,T.guards_iff.mpr ⟨hj,u,aj⟩,y.trans u⟩)
  rintro ⟨⟨i,a,e,v⟩,h⟩
  refine ⟨⟨i,T.group_iff.mpr ⟨e,a⟩,v.trans e⟩,?_⟩
  rintro ⟨j,m,t⟩
  obtain ⟨hj,q,no⟩ := T.guards_iff.mp m
  have p := q.symm.trans (h j hj no (t.trans q.symm))
  cases d <;> contradiction

def majority (l c r : Bool) := (l && c) || ((l || c) && r)

noncomputable def vote (x : Word) := majority (T.signal true x) (x T.r) (T.signal false x)

theorem vote_base (c : Bool) : T.vote (base T.r c) = c := by
  have off (d) : ¬T.Fires d (base T.r c) := by
    intro h
    obtain ⟨i,a,_,v⟩ := ((T.fires_iff _ _).mp h).1
    simp [base,(T.vert _ (T.forced_mem a)).1] at v
  simp [vote,majority,signal,off,base]

theorem vote_one {i} (ai : T.A i) (c : Bool) : T.vote (one T.r i c) = sign T.r i := by
  have eq (d) : T.Fires d (one T.r i c) ↔ sign T.r i = d := by
    rw [T.fires_iff]
    constructor
    · rintro ⟨⟨j,aj,s,v⟩,_⟩
      by_cases e : j = i
      · exact e ▸ s
      simp [one,e,base,(T.vert _ (T.forced_mem aj)).1] at v
    intro s
    refine ⟨⟨i,ai,s,by simp [one]⟩,?_⟩
    intro j m no h
    have e : j ≠ i := fun q => no (q.symm ▸ ai)
    simp [one,e,base,(T.vert _ m).1] at h
  unfold vote signal
  simp only [eq]
  cases s : sign T.r i <;> simp [majority]

theorem vote_two {i j} (e : T.E i j) :
    T.vote (two T.r i j (!(sign T.r i))) = !(sign T.r i) := by
  obtain ⟨ir,_,jr,_,diff⟩ := T.ends _ _ e
  let x := two T.r i j (!(sign T.r i))
  have c : x T.r = !(sign T.r i) := by simp [x,two,one,base,Ne.symm ir,Ne.symm jr]
  have only (w) (m : w ∈ T.C) (h : x w = sign T.r w) : w = i ∨ w = j := by
    by_cases a : w = i
    · exact .inl a
    by_cases b : w = j
    · exact .inr b
    simp [x,two,b,one,a,base,(T.vert _ m).1] at h
  have rescue (p : T.Fires (sign T.r i) x) : T.Fires (sign T.r j) x := by
    obtain ⟨⟨w,a,s,y⟩,guard⟩ := (T.fires_iff _ _).mp p
    have ai : T.A i := by
      rcases only w (T.forced_mem a) y with q|q
      · exact q ▸ a
      subst w; exact False.elim (diff s.symm)
    have aj : T.A j := by
      apply Classical.byContradiction
      intro no
      exact diff (guard j ((T.cover _).mpr (.inr ⟨i,ai,e⟩)) no (by simp [x,two])).symm
    apply (T.fires_iff _ _).mpr
    refine ⟨⟨j,aj,rfl,by simp [x,two]⟩,?_⟩
    intro k mk nk h
    rcases only k mk h with eq|eq
    · exact False.elim (nk (eq.symm ▸ ai))
    exact False.elim (nk (eq.symm ▸ aj))
  change majority (T.signal true x) (x T.r) (T.signal false x) = _
  rw [c]
  have aux (s t l r : Bool) (st : s ≠ t)
      (h : (if s then l else r) = s → (if t then l else r) = t) :
      majority l (!s) r = (!s) := by
    cases s <;> cases t <;> cases l <;> cases r <;> simp_all [majority]
  apply aux _ (sign T.r j) _ _ diff
  have eq (d : Bool) : (if d then T.signal true x else T.signal false x) = d ↔
      T.Fires d x := by cases d <;> exact T.count_one _ _
  exact fun h => (eq _).mpr (rescue ((eq _).mp h))

theorem vote_pass : Pass T T.vote :=
  ⟨T.vote_base,fun _ a => T.vote_one a _,fun _ _ e => T.vote_two e⟩

end Table
end Protect
