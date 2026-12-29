import Trace
/- AI generated. No human review. -/
namespace Protect
variable {r a b : Wire} {s : List Wire} {f : Word → Bool} {g : Gate} {m : Nat}

def Marked (r : Wire) (s : List Wire) (i : Wire) := i = r ∨ i ∈ s

structure Cone (r : Wire) (s : List Wire) (f : Word → Bool) (m : Nat) : Prop where
  outside : r ∉ s
  unique : s.Nodup
  uses : Uses r s f
  cost : s.length ≤ m
  trace : s.length = m → Nonempty (Trace r s f)

theorem Cone.grow (h : Cone r s f m) (l : Link g a b)
    (p : Marked r s a) (q : ¬Marked r s b) :
    Cone r (b::s) (fun x => f (cmp g x)) (m+1) := by
  have br : b ≠ r := fun e => q (.inl e)
  have bs : b ∉ s := fun e => q (.inr e)
  refine ⟨by simp [Ne.symm br,h.outside],List.nodup_cons.mpr ⟨bs,h.unique⟩,?_,
    Nat.succ_le_succ h.cost,?_⟩
  · intro x y e w
    have aux (i) (hi : Marked r s i) : x i = y i := by
      rcases hi with eq | t
      · subst i; exact e
      exact w i (.tail _ t)
    have agree (i) (hi : Marked r s i) : cmp g x i = cmp g y i := by
      by_cases ia : i = a
      · subst i; exact l.agree x y (aux a p) (w b (.head _))
      have ib : i ≠ b := fun u => q (u ▸ hi)
      rw [l.rest x ia ib,l.rest y ia ib,aux i hi]
    exact h.uses _ _ (agree r (.inl rfl)) (fun i u => agree i (.inr u))
  · intro len
    obtain ⟨z⟩ := h.trace (Nat.succ.inj len)
    by_cases ar : a = r
    · subst a; exact z.extendCentre l br bs h.outside
    exact z.extendSide l (p.resolve_left ar) ar br bs

theorem Cone.stay (h : Cone r s f m) (same : Marked r s g.1 ↔ Marked r s g.2) :
    Cone r s (fun x => f (cmp g x)) (m+1) := by
  refine ⟨h.outside,h.unique,?_,Nat.le.step h.cost,
    fun eq => False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le h.cost) eq)⟩
  intro x y e w
  have aux (i) (hi : Marked r s i) : x i = y i := by
    rcases hi with eq | t
    · subst i; exact e
    exact w i t
  have agree (i) (hi : Marked r s i) : cmp g x i = cmp g y i := by
    by_cases ia : i = g.1
    · subst i; simp [cmp,aux _ hi,aux _ (same.mp hi)]
    by_cases ib : i = g.2
    · subst i; simp [cmp,aux _ hi,aux _ (same.mpr hi)]
    rw [cmp_rest x ia ib,cmp_rest y ia ib,aux _ hi]
  exact h.uses _ _ (agree r (.inl rfl)) (fun i u => agree i (.inr u))

theorem cone {n : Nat} (r : Wire) (gs : Net) (ok : legal n gs) :
    ∃ s, Cone r s (fun x => run gs x r) gs.length := by
  induction gs with
  | nil =>
    refine ⟨[],by simp,by simp,fun _ _ h _ => h,Nat.le_refl _,?_⟩
    intro _
    exact ⟨⟨0,fun _ => 0,fun _ => false,fun _ _ => False,
      by simp,by simp,by simp,fun _ _ => rfl,by simp⟩⟩
  | cons g gs ih =>
    obtain ⟨s,h⟩ := ih (fun t u => ok t (.tail _ u))
    have lt := (ok g (.head _)).1
    by_cases a : Marked r s g.1
    · by_cases b : Marked r s g.2
      · exact ⟨s,h.stay (g:=g) (iff_of_true a b)⟩
      exact ⟨_,h.grow (g:=g) (.inl ⟨rfl,lt⟩) a b⟩
    by_cases b : Marked r s g.2
    · exact ⟨_,h.grow (g:=g) (.inr ⟨rfl,lt⟩) b a⟩
    exact ⟨s,h.stay (g:=g) (iff_of_false a b)⟩

variable {T : Table}

theorem forced (p : Pass T f) (u : Uses T.r s f) : T.C ⊆ s := by
  intro i hi
  have ne := (T.vert i hi).1
  apply Classical.byContradiction
  intro no
  have rest (j) (hj : j ∈ s) : j ≠ i := fun e => no (e ▸ hj)
  rcases (T.cover i).mp hi with a|⟨j,aj,e⟩
  · have h := u (one T.r i (!(sign T.r i))) (base T.r (!(sign T.r i)))
      (by simp [one,Ne.symm ne]) (fun j hj => by simp [one,rest j hj])
    rw [p.2.1 i a,p.1] at h
    cases v : sign T.r i <;> simp [v] at h
  · have h := u (two T.r j i (!(sign T.r j))) (one T.r j (!(sign T.r j)))
      (by simp [two,Ne.symm ne]) (fun k hk => by simp [two,rest k hk])
    rw [p.2.2 j i e,p.2.1 j aj] at h
    cases v : sign T.r j <;> simp [v] at h

theorem size_le {u v : List Wire} (hu : u.Nodup) (sub : u ⊆ v) :
    u.length ≤ v.length := by
  induction u generalizing v with
  | nil => exact Nat.zero_le _
  | cons i u ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hu
    have mem : i ∈ v := sub (.head _)
    have le := ih (v:=v.erase i) nd (by
      intro j hj
      have neq : j ≠ i := fun e => ne (e ▸ hj)
      exact (List.mem_erase_of_ne neq).mpr (sub (.tail _ hj)))
    rw [List.length_erase_of_mem mem] at le
    have pos : 0 < v.length := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

theorem lower {gs : Net} (h : Works T gs) : T.C.length ≤ gs.length := by
  obtain ⟨_,c⟩ := cone T.r gs h.1
  exact Nat.le_trans (size_le T.unique (forced h.2 c.uses)) c.cost

#print axioms lower
end Protect
