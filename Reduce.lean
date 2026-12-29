import Model
/- AI generated. No human review. Ascending reductions and guarded blocks. -/
namespace Protect
variable {n r i j : Nat} {s u v : List Nat} {a b : Net}

theorem run_cat (l m : Net) (x : Word) : run (l ++ m) x = run m (run l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih => exact ih (cmp g x)

theorem legal_cat (p : legal n a) (q : legal n b) : legal n (a ++ b) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact p g h
  exact q g h

def pair (i j : Nat) : Gate := if i < j then (i,j) else (j,i)

theorem single_ok (ni : i < n) (nj : j < n) (e : i ≠ j) : legal n [pair i j] := by
  intro g h
  have eq := List.mem_singleton.mp h
  subst g
  unfold pair
  split
  · rename_i h; exact ⟨h,nj⟩
  · rename_i h; exact ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) e.symm,ni⟩

theorem pair_else (x : Word) {k : Nat} (a : k ≠ i) (b : k ≠ j) :
    cmp (pair i j) x k = x k := by
  unfold pair
  split <;> simp [cmp,a,b]

def Leads (d : Bool) (i j : Nat) : Prop :=
  if d then j < i else i < j

theorem pair_either {d : Bool} (h : Leads d i j) (x : Word) :
    cmp (pair i j) x i = d ↔ x i = d ∨ x j = d := by
  cases d <;> simp [Leads] at h
  · cases e : x i <;> simp [pair,h,cmp,e]
  · simp [pair,Nat.not_lt_of_ge (Nat.le_of_lt h),cmp,Nat.ne_of_gt h,or_comm]

theorem pair_both {d : Bool} (h : Leads d j i) (x : Word) :
    cmp (pair i j) x i = d ↔ x i = d ∧ x j = d := by
  cases d <;> simp [Leads] at h
  · simp [pair,Nat.not_lt_of_ge (Nat.le_of_lt h),cmp,Nat.ne_of_gt h,and_comm]
  · simp [pair,h,cmp]

def Bounded (n : Nat) (s : List Nat) := ∀ i ∈ s, i < n
def Hit (d : Bool) (s : List Nat) (x : Word) := ∃ i ∈ s, x i = d
def Off (s : List Nat) (a : Net) := ∀ x i, i ∉ s → run a x i = x i

theorem reduce (d : Bool) (hu : Bounded n u) (nd : u.Nodup) (ne : u ≠ []) :
    ∃ (a : Net) (i : Nat), i ∈ u ∧ legal n a ∧ a.length + 1 = u.length ∧ Off u a ∧
      ∀ x, run a x i = d ↔ Hit d u x := by
  induction u with
  | nil => contradiction
  | cons j u ih =>
    by_cases z : u = []
    · subst u
      exact ⟨[],j,.head _,by simp [legal],rfl,fun _ _ _ => rfl,by simp [run,Hit]⟩
    obtain ⟨ju,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨a,i,hi,ok,len,off,res⟩ := ih (fun k h => hu k (.tail _ h)) nd' z
    have ji : j ≠ i := by rintro rfl; contradiction
    have gen (p q : Nat) (mp : p ∈ j::u) (mq : q ∈ j::u) (e : p ≠ q)
        (which : (p=j ∧ q=i) ∨ (p=i ∧ q=j)) (l : Leads d p q) :
        ∃ (a : Net) (i : Nat), i ∈ j::u ∧ legal n a ∧ a.length + 1 = (j::u).length ∧
          Off (j::u) a ∧ ∀ x, run a x i = d ↔ Hit d (j::u) x := by
      refine ⟨a ++ [pair p q],p,mp,legal_cat ok (single_ok (hu p mp) (hu q mq) e),
        by simp [len],?_,?_⟩
      · intro x k hk
        have kp : k ≠ p := fun eq => hk (eq.symm ▸ mp)
        have kq : k ≠ q := fun eq => hk (eq.symm ▸ mq)
        rw [run_cat]
        exact (pair_else (run a x) kp kq).trans (off x k (fun t => hk (.tail _ t)))
      intro x
      rw [run_cat]
      change cmp (pair p q) (run a x) p = d ↔ _
      rw [pair_either l]
      have splitHit : Hit d (j::u) x ↔ x j = d ∨ Hit d u x := by
        simp [Hit,or_and_right,exists_or]
      rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [off x _ ju,res,splitHit] <;> first | rfl | exact or_comm
    by_cases l : Leads d j i
    · exact gen j i (.head _) (.tail _ hi) ji (.inl ⟨rfl,rfl⟩) l
    have l' : Leads d i j := by cases d <;> simp [Leads] at * <;> omega
    exact gen i j (.tail _ hi) (.head _) ji.symm (.inr ⟨rfl,rfl⟩) l'

def OnSide (r : Nat) (d : Bool) (u : List Nat) :=
  ∀ i ∈ u, i ≠ r ∧ sign r i = d

theorem side_lt {d : Bool} (ir : i ≠ r) (s : sign r i = d) : Leads d r i := by
  cases d with
  | false =>
    have h : r ≤ i := by simpa [sign] using s
    exact Nat.lt_of_le_of_ne h ir.symm
  | true => exact (show i < r from of_decide_eq_true s)

theorem apart {d : Bool} (l : OnSide r d u) (h : OnSide r (!d) v) (m : i ∈ u) :
    i ∉ v := by
  intro k
  have t := (l _ m).2.symm.trans (h _ k).2
  cases d <;> contradiction

def Fire (d : Bool) (u v : List Nat) (x : Word) := Hit d u x ∧ ¬Hit (!d) v x

theorem prepare {d : Bool} (hu : Bounded n u) (hv : Bounded n v)
    (l : OnSide r d u) (h : OnSide r (!d) v) (nd : u.Nodup) (nd' : v.Nodup) (ne : u ≠ []) :
    ∃ (a : Net) (i : Nat), i ∈ u ∧ legal n a ∧ a.length + 1 = u.length + v.length ∧
      Off (u ++ v) a ∧ ∀ x, run a x i = d ↔ Fire d u v x := by
  obtain ⟨a,i,mi,ok,len,off,res⟩ := reduce d hu nd ne
  by_cases z : v = []
  · subst v
    exact ⟨a,i,mi,ok,by simp [len],by simpa using off,by simpa [Fire,Hit] using res⟩
  obtain ⟨b,j,mj,ok',len',off',res'⟩ := reduce (!d) hv nd' z
  have nv := apart l h mi
  have e : i ≠ j := fun eq => nv (eq.symm ▸ mj)
  have leads : Leads d j i := by
    have p := l _ mi
    have q := h _ mj
    have l₁ := side_lt p.1 p.2
    have l₂ := side_lt q.1 q.2
    cases d
    · exact Nat.lt_trans (show j < r from l₂) (show r < i from l₁)
    · exact Nat.lt_trans (show i < r from l₁) (show r < j from l₂)
  refine ⟨a ++ b ++ [pair i j],i,mi,legal_cat (legal_cat ok ok')
    (single_ok (hu _ mi) (hv _ mj) e),?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · intro x k hk
    simp only [List.mem_append,not_or] at hk
    have ki : k ≠ i := fun eq => hk.1 (eq.symm ▸ mi)
    have kj : k ≠ j := fun eq => hk.2 (eq.symm ▸ mj)
    rw [run_cat,run_cat]
    change cmp (pair i j) (run b (run a x)) k = x k
    rw [pair_else _ ki kj,off' _ _ hk.2,off _ _ hk.1]
  intro x
  have hvx : Hit (!d) v (run a x) ↔ Hit (!d) v x := by
    have eq (k) (mk : k ∈ v) : run a x k = x k :=
      off _ _ (fun t => apart l h t mk)
    constructor
    · rintro ⟨k,mk,t⟩; exact ⟨k,mk,(eq k mk).symm.trans t⟩
    rintro ⟨k,mk,t⟩; exact ⟨k,mk,(eq k mk).trans t⟩
  have dual (w : Bool) : w = d ↔ w ≠ (!d) := by cases w <;> cases d <;> decide
  rw [run_cat,run_cat]
  change cmp (pair i j) (run b (run a x)) i = d ↔ _
  rw [pair_both leads,off' _ _ nv,res,dual (run b _ j),Ne,res',hvx]
  rfl
end Protect
