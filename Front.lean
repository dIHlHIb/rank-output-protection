import Boundary
import Exact
/- AI generated. No human review. Optimality for a fixed clean front. -/
namespace Protect
variable {n r : Nat} {f a : Net}

/-- The front may lose one gate, or the suffix may lose one. Each includes no loss. -/
def Protected (n r : Nat) (f a : Net) :=
  legal n a ∧ ∀ c x, Critical n r c x →
    (∀ h, Skip f h → run (h ++ a) x r = c) ∧
    (∀ b, Skip a b → run (f ++ b) x r = c)

theorem bridge (rn : r < n) (ok : Correct n r f) :
    Protected n r f a ↔ Works (profile n r f rn) a := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,(pass_iff rn ok a ha).mpr ?_⟩
    rintro c y ⟨x,g,hx,skip,rfl⟩
    rw [←run_cat]
    exact (h c x hx).1 g skip
  rintro ⟨ha,p⟩
  refine ⟨ha,?_⟩
  intro c x hx
  constructor
  · intro g skip
    rw [run_cat]
    exact (pass_iff rn ok a ha).mp p c _ ⟨x,g,hx,skip,rfl⟩
  intro b skip
  rw [run_cat,sorted_out ok hx,run_base (skip.legal_out ha)]
  simp [base]

def Best (n r : Nat) (f : Net) (k : Nat) :=
  (∃ a, Protected n r f a ∧ a.length = k) ∧ ∀ a, Protected n r f a → k ≤ a.length

/-- The graph, including its set of vertices, is derived from the given front. -/
theorem fixedFront (n r : Nat) (f : Net) (rn : r < n) (ok : Correct n r f) :
    let T := profile n r f rn
    (Nonempty (Order T) → Best n r f T.C.length) ∧
    (¬Nonempty (Order T) → Best n r f (T.C.length + 1)) := by
  let T := profile n r f rn
  have transfer (k) (q : Optimal T k) : Best n r f k := by
    obtain ⟨⟨a,h,l⟩,lb⟩ := q
    exact ⟨⟨a,(bridge rn ok).mpr h,l⟩,fun b p => lb b ((bridge rn ok).mp p)⟩
  exact ⟨fun h => transfer _ ((exactCost T).1 h),fun h => transfer _ ((exactCost T).2 h)⟩

#print axioms sorted_out
#print axioms Skip.close
#print axioms bridge
#print axioms fixedFront
end Protect
