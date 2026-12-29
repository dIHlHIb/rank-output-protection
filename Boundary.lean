import Slices
/- AI generated. No human review. An omission can only produce three kinds of test. -/
namespace Protect
variable {n r : Nat} {y : Word} {c : Bool} {f : Net}

def Vertex (n r i : Nat) := i ≠ r ∧ i < n
def Opp (n r i j : Nat) :=
  i ≠ r ∧ i < n ∧ j ≠ r ∧ j < n ∧ sign r i ≠ sign r j

theorem classify (h : Near n (base r c) y) :
    y = base r c ∨
    (∃ i, Vertex n r i ∧ c = sign r i ∧ y = one r i (!(sign r i))) ∨
    (∃ i j, Opp n r i j ∧ c = (!(sign r i)) ∧ y = two r i j c) := by
  rcases near_cases h with eq | ⟨i,j,ni,nj,ij,li,uj,ui,lj,rest⟩
  · exact .inl eq.symm
  right
  by_cases ir : i = r
  · subst i
    have jr := Ne.symm ij
    have sj : sign r j = false := by simpa [base,jr] using uj
    have z : c = false := by simpa [base] using li
    refine .inl ⟨j,⟨jr,nj⟩,z.trans sj.symm,?_⟩
    funext k
    by_cases a : k = r
    · subst k; simp [one,ij,base,sj,ui]
    by_cases b : k = j
    · subst k; simp [one,lj,sj]
    rw [rest _ a b]
    simp [one,b,base,a]
  have si : sign r i = true := by simpa [base,ir] using li
  by_cases jr : j = r
  · subst j
    have z : c = true := by simpa [base] using uj
    refine .inl ⟨i,⟨ij,ni⟩,z.trans si.symm,?_⟩
    funext k
    by_cases a : k = r
    · subst k; simp [one,Ne.symm ij,base,si,lj]
    by_cases b : k = i
    · subst k; simp [one,ui,si]
    rw [rest _ b a]
    simp [one,b,base,a]
  have sj : sign r j = false := by simpa [base,jr] using uj
  right
  cases c
  · refine ⟨i,j,⟨ir,ni,jr,nj,by simp [si,sj]⟩,by simp [si],?_⟩
    funext k
    by_cases a : k = i
    · subst k; simp [two,ij,one,ui,si]
    by_cases b : k = j
    · subst k; simp [two,lj,sj]
    simp [two,one,a,b,rest _ a b]
  refine ⟨j,i,⟨jr,nj,ir,ni,by simp [si,sj]⟩,by simp [sj],?_⟩
  funext k
  by_cases a : k = i
  · subst k; simp [two,ui,si]
  by_cases b : k = j
  · subst k; simp [two,Ne.symm ij,one,lj,sj]
  simp [two,one,a,b,rest _ a b]

def Appears (n r : Nat) (f : Net) (c : Bool) (y : Word) :=
  ∃ x h, Critical n r c x ∧ Skip f h ∧ run h x = y

def singles (n r : Nat) (f : Net) (i : Nat) :=
  Vertex n r i ∧ Appears n r f (sign r i) (one r i (!(sign r i)))

def arcs (n r : Nat) (f : Net) (i j : Nat) :=
  Opp n r i j ∧ Appears n r f (!(sign r i)) (two r i j (!(sign r i)))

def matters (n r : Nat) (f : Net) (i : Nat) :=
  singles n r f i ∨ ∃ j, singles n r f j ∧ arcs n r f j i

theorem matters_vertex {i} (h : matters n r f i) : Vertex n r i := by
  rcases h with a | ⟨j,_,e,_⟩
  · exact a.1
  exact ⟨e.2.2.1,e.2.2.2.1⟩

open Classical in
noncomputable def profile (n r : Nat) (f : Net) (rn : r < n) : Table where
  n := n
  r := r
  A := singles n r f
  E := arcs n r f
  C := (List.range n).filter (fun i => decide (matters n r f i))
  centre := rn
  vert := by
    intro i h
    exact matters_vertex (of_decide_eq_true (List.mem_filter.mp h).2)
  ends := fun _ _ h => h.1
  cover := by
    intro i
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨(matters_vertex h).2,h⟩⟩
  unique := List.nodup_range.filter _

theorem appears_near (ok : Correct n r f) (h : Appears n r f c y) :
    Near n (base r c) y := by
  obtain ⟨x,g,hx,skip,rfl⟩ := h
  rw [←sorted_out ok hx]
  exact skip.close ok.1 x

theorem pass_iff (rn : r < n) (ok : Correct n r f) (a : Net) (ha : legal n a) :
    Pass (profile n r f rn) (fun x => run a x r) ↔
      ∀ c y, Appears n r f c y → run a y r = c := by
  constructor
  · intro p c y hy
    rcases classify (appears_near ok hy) with eq|⟨i,vi,e,eq⟩|⟨i,j,op,e,eq⟩
    · subst y; exact p.1 c
    · subst y; subst c; exact p.2.1 i ⟨vi,hy⟩
    subst y; subst c; exact p.2.2 i j ⟨op,hy⟩
  intro h
  refine ⟨?_,fun _ m => h _ _ m.2,fun _ _ m => h _ _ m.2⟩
  intro c
  change run a (base r c) r = c
  rw [run_base ha]; simp [base]

end Protect
