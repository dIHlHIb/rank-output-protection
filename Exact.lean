import Necessary
import Schedule
import Vote
/- AI generated. No human review. End-to-end optimality on the binary test table. -/
namespace Protect
namespace Table
variable (T : Table)

noncomputable def Parts (d : Bool) := T.group d ++ T.guards d

theorem parts_mem {i d} (m : i ∈ T.Parts d) :
    i ∈ T.C ∧ ((sign T.r i = d ∧ T.A i) ∨ (sign T.r i = (!d) ∧ ¬T.A i)) := by
  rcases List.mem_append.mp m with a|b
  · have h := T.group_iff.mp a
    exact ⟨T.forced_mem h.2,.inl h⟩
  have h := T.guards_iff.mp b
  exact ⟨h.1,.inr h.2⟩

theorem disjoint {i} (a : i ∈ T.Parts true) (b : i ∈ T.Parts false) : False := by
  have u := (T.parts_mem a).2
  have v := (T.parts_mem b).2
  rcases u with u|u <;> rcases v with v|v <;> simp_all

theorem side_net (bad : ¬Nonempty (Order T)) (d : Bool) :
    ∃ (a : Net) (i : Wire), i ∈ T.group d ∧ legal T.n a ∧
      a.length + 1 = (T.group d).length + (T.guards d).length ∧
      Off (T.Parts d) a ∧ ∀ x, run a x i = T.signal d x := by
  have lu : OnSide T.r d (T.group d) := by
    intro i m
    obtain ⟨s,h⟩ := T.group_iff.mp m
    exact ⟨(T.vert _ (T.forced_mem h)).1,s⟩
  have lv : OnSide T.r (!d) (T.guards d) := by
    intro i m
    obtain ⟨h,s,_⟩ := T.guards_iff.mp m
    exact ⟨(T.vert _ h).1,s⟩
  have bu : Bounded T.n (T.group d) := fun i m =>
    (T.vert i (T.forced_mem (T.group_iff.mp m).2)).2
  have bv : Bounded T.n (T.guards d) := fun i m => (T.vert i (T.guards_iff.mp m).1).2
  have nd : (T.group d).Nodup := T.unique.filter _
  have ng : (T.guards d).Nodup := T.unique.filter _
  obtain ⟨a,i,m,ok,len,off,res⟩ := prepare bu bv lu lv nd ng (T.nonempty bad d)
  refine ⟨a,i,m,ok,len,off,?_⟩
  intro x
  have q : run a x i = d ↔ T.signal d x = d := (res x).trans (T.count_one _ _).symm
  exact (show ∀ b c k : Bool, (b = k ↔ c = k) → b = c by decide) _ _ _ q

theorem local_signal (x y : Word) (d : Bool) (eq : ∀ i ∈ T.Parts d, x i = y i) :
    T.signal d x = T.signal d y := by
  have aux (l : List Wire) (v : Bool) (h : l ⊆ T.Parts d) :
      Hit v l x ↔ Hit v l y := by
    constructor
    · rintro ⟨i,m,p⟩; exact ⟨i,m,(eq i (h m)).symm.trans p⟩
    rintro ⟨i,m,p⟩; exact ⟨i,m,(eq i (h m)).trans p⟩
  unfold signal Fires Fire
  rw [aux (T.group d) d (by intro i m; exact List.mem_append.mpr (.inl m)),
      aux (T.guards d) (!d) (by intro i m; exact List.mem_append.mpr (.inr m))]

def finish (i r j : Wire) : Net := [(i,r),(r,j),(i,r)]

theorem final_vote {i r j : Nat} (l : i < r) (u : r < j) (x : Word) :
    run (finish i r j) x r = majority (x i) (x r) (x j) := by
  simp [run,finish,cmp,majority,Nat.ne_of_lt l,Nat.ne_of_gt l,
    Nat.ne_of_lt u,Nat.ne_of_gt u,Nat.ne_of_gt (Nat.lt_trans l u),Nat.ne_of_lt (Nat.lt_trans l u)]

theorem fallback (bad : ¬Nonempty (Order T)) :
    ∃ a, Works T a ∧ a.length = T.C.length + 1 := by
  obtain ⟨a,i,mi,ok,len,off,lres⟩ := T.side_net bad true
  obtain ⟨b,j,mj,ok',len',off',rres⟩ := T.side_net bad false
  have il : i ∈ T.Parts true := List.mem_append.mpr (.inl mi)
  have jr : j ∈ T.Parts false := List.mem_append.mpr (.inl mj)
  have lo : i < T.r := of_decide_eq_true (T.group_iff.mp mi).1
  have hi : T.r < j :=
    (show Leads false T.r j from side_lt (T.vert j (T.parts_mem jr).1).1
      (T.group_iff.mp mj).1)
  have endOK : legal T.n (finish i T.r j) := by
    intro g m
    have v := T.centre
    have w := (T.vert j (T.parts_mem jr).1).2
    simp only [finish,List.mem_cons,List.not_mem_nil] at m
    rcases m with rfl|rfl|rfl|f
    · exact ⟨lo,v⟩
    · exact ⟨hi,w⟩
    · exact ⟨lo,v⟩
    contradiction
  have centreOff (d) : T.r ∉ T.Parts d :=
    fun m => (T.vert _ (T.parts_mem m).1).1 rfl
  let z := a ++ b ++ finish i T.r j
  have eq : (fun x => run z x T.r) = T.vote := by
    funext x
    have right := T.local_signal (run a x) x false
      (fun k hk => off x k (fun mem => T.disjoint mem hk))
    unfold z vote
    rw [run_cat,run_cat,final_vote lo hi,off' _ i (T.disjoint il),lres,
      off' _ _ (centreOff false),off _ _ (centreOff true),rres,right]
  refine ⟨z,⟨legal_cat (legal_cat ok ok') endOK,?_⟩,?_⟩
  · rw [eq]
    exact T.vote_pass
  have total := T.count_groups
  unfold z finish
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

end Table

theorem exactCost (T : Table) : Claim T := by
  constructor
  · rintro ⟨o⟩
    exact ⟨o.sufficient,fun _ h => lower h⟩
  intro bad
  refine ⟨T.fallback bad,?_⟩
  intro gs works
  exact Nat.lt_of_not_ge (fun le => bad (necessary works le))

#print axioms Table.fallback
#print axioms exactCost
end Protect
