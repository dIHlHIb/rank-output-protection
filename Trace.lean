import Model
/- AI generated. No human review.
   Backward marking stores the noncentral wires in a list.
   A tight cone also records the order of possible overrides at the centre. -/
namespace Protect

def Uses (r : Wire) (s : List Wire) (f : Word → Bool) : Prop :=
  ∀ x y, x r = y r → (∀ i ∈ s, x i = y i) → f x = f y

structure Trace (r : Wire) (s : List Wire) (f : Word → Bool) where
  depth : Nat
  time : Wire → Nat
  side : Nat → Bool
  fire : Word → Nat → Prop
  bound : ∀ i ∈ s, time i < depth
  depends : ∀ x y t, (∀ i ∈ s, time i = t → x i = y i) → (fire x t ↔ fire y t)
  quiet : ∀ c t, t < depth → ¬fire (base r c) t
  none : ∀ x, (∀ t, t < depth → ¬fire x t) → f x = x r
  first : ∀ x t, t < depth → fire x t → (∀ u, u < t → ¬fire x u) → f x = side t

variable {r a b : Wire} {s : List Wire} {f : Word → Bool}

theorem cmp_rest (x : Word) {g : Gate} {i : Wire} (h : i ≠ g.1) (j : i ≠ g.2) :
    cmp g x i = x i := by simp [cmp,h,j]

theorem cmp_base {g : Gate} (lt : g.1 < g.2) (r : Wire) (c : Bool) :
    cmp g (base r c) = base r c := by
  funext i
  by_cases h : g.1 < r
  · have h₀ : base r c g.1 = false := by simp [base,sign,h, Nat.ne_of_lt h]
    unfold cmp
    split
    · subst i; simp [h₀]
    split
    · subst i; simp [h₀]
    rfl
  · have u : r < g.2 := Nat.lt_of_le_of_lt (Nat.le_of_not_lt h) lt
    have h₁ : base r c g.2 = true := by
      simp [base,sign,Nat.ne_of_gt u, Nat.not_lt_of_ge (Nat.le_of_lt u)]
    unfold cmp
    split
    · subst i; simp [h₁]
    split
    · subst i; simp [h₁]
    rfl

/-- Gate seen in reverse, from its marked end a towards a fresh end b. -/
def Link (g : Gate) (a b : Wire) : Prop :=
  (g = (a,b) ∧ a < b) ∨ (g = (b,a) ∧ b < a)

variable {g : Gate}

theorem Link.rest (link : Link g a b) (x : Word) {i : Wire} (ia : i ≠ a) (ib : i ≠ b) :
    cmp g x i = x i := by
  rcases link with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [cmp,ia,ib]

theorem Link.agree (link : Link g a b) (x y : Word) (p : x a = y a) (q : x b = y b) :
    cmp g x a = cmp g y a := by
  rcases link with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [cmp,p,q]

theorem Link.centre (link : Link g r b) (x : Word) :
    cmp g x r = if x b = sign r b then sign r b else x r := by
  rcases link with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · cases e : x b <;> simp [cmp,sign,e,Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · cases e : x b <;> simp [cmp,sign,e,h,Nat.ne_of_gt h]

theorem Trace.extendSide (z : Trace r s f) (link : Link g a b) (ha : a ∈ s)
    (ar : a ≠ r) (br : b ≠ r) (hb : b ∉ s) :
    Nonempty (Trace r (b :: s) (fun x => f (cmp g x))) := by
  refine ⟨⟨z.depth, fun i => if i = b then z.time a else z.time i,
    z.side, fun x => z.fire (cmp g x), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rcases List.mem_cons.mp hi with h|h
    · subst i; simp [z.bound a ha]
    have ne : i ≠ b := fun e => hb (e ▸ h)
    simp [ne, z.bound i h]
  · intro x y t h
    apply z.depends
    intro i hi e
    have ne : i ≠ b := fun eq => hb (eq ▸ hi)
    have eq := h i (.tail _ hi) (by simp [ne,e])
    by_cases m : i = a
    · subst i; exact link.agree x y eq (h b (.head _) (by simp [e]))
    rw [link.rest x m ne,link.rest y m ne,eq]
  · intro c t ht
    have lt : g.1 < g.2 := by rcases link with ⟨rfl,h⟩|⟨rfl,h⟩ <;> exact h
    dsimp only
    rw [cmp_base lt]
    exact z.quiet c t ht
  · intro x h
    exact (z.none _ h).trans (link.rest x (Ne.symm ar) (Ne.symm br))
  · exact fun x t ht => z.first (cmp g x) t ht

theorem Trace.extendCentre (z : Trace r s f) (link : Link g r b)
    (br : b ≠ r) (hb : b ∉ s) (hr : r ∉ s) :
    Nonempty (Trace r (b :: s) (fun x => f (cmp g x))) := by
  let fire' := fun (x : Word) (t : Nat) =>
    if t = z.depth then x b = sign r b else z.fire x t
  have old (x : Word) (t : Nat) (lt : t < z.depth) :
      fire' x t ↔ z.fire (cmp g x) t := by
    simp only [fire', if_neg (Nat.ne_of_lt lt)]
    apply z.depends
    intro i hi _
    exact (link.rest x (fun e => hr (e ▸ hi)) (fun e => hb (e ▸ hi))).symm
  refine ⟨⟨z.depth+1,fun i => if i = b then z.depth else z.time i,
    fun t => if t = z.depth then sign r b else z.side t,fire',?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    rcases List.mem_cons.mp hi with h|h
    · subst i; simp
    have := z.bound i h
    dsimp only
    split <;> omega
  · intro x y t h
    by_cases e : t = z.depth
    · subst t
      simp only [fire',if_pos rfl,h b (.head _) (by simp)]
    simp only [fire',if_neg e]
    apply z.depends
    intro i hi ht
    have ne : i ≠ b := fun eq => hb (eq ▸ hi)
    exact h _ (.tail _ hi) (by simp [ne,ht])
  · intro c t ht
    by_cases e : t = z.depth
    · simp [fire',e,base,br]
    simpa [fire',e] using z.quiet c t (by omega)
  · intro x h
    have a := z.none (cmp g x) (fun t lt u => h t (by omega) ((old x t lt).mpr u))
    have ne : x b ≠ sign r b := by simpa [fire'] using h z.depth (by omega)
    rw [a,link.centre,if_neg ne]
  · intro x t ht yes no
    dsimp only
    by_cases e : t = z.depth
    · subst t
      have a := z.none (cmp g x) (fun u lt v => no u lt ((old x u lt).mpr v))
      have eq : x b = sign r b := by simpa [fire'] using yes
      rw [a,link.centre,if_pos eq,if_pos rfl]
    have lt : t < z.depth := by omega
    rw [if_neg e]
    exact z.first _ _ lt ((old x t lt).mp yes)
      (fun u l v => no u l ((old x u (by omega)).mpr v))
end Protect
