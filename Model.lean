import Std
/- AI generated. No human review. See PROOF.md, sections 1 and 2. -/
namespace Protect
abbrev Wire := Nat
abbrev Word := Wire → Bool
abbrev Gate := Wire × Wire
abbrev Net := List Gate

def cmp (g : Gate) (x : Word) : Word := fun i =>
  if i = g.1 then x g.1 && x g.2 else if i = g.2 then x g.1 || x g.2 else x i

def run : Net → Word → Word
  | [], x => x
  | g :: gs, x => run gs (cmp g x)

def legal (n : Nat) (gs : Net) : Prop :=
  ∀ g ∈ gs, g.1 < g.2 ∧ g.2 < n

def sign (r i : Wire) : Bool := decide (i < r)

def base (r : Wire) (c : Bool) : Word := fun i =>
  if i = r then c else !(sign r i)

def one (r i : Wire) (c : Bool) : Word := fun w =>
  if w = i then sign r i else base r c w

def two (r i j : Wire) (c : Bool) : Word := fun w =>
  if w = j then sign r j else one r i c w

/-- C lists the forced wires and their immediate out-neighbours, without repetition. -/
structure Table where
  n : Nat
  r : Wire
  A : Wire → Prop
  E : Wire → Wire → Prop
  C : List Wire
  centre : r < n
  vert : ∀ i ∈ C, i ≠ r ∧ i < n
  ends : ∀ i j, E i j → i ≠ r ∧ i < n ∧ j ≠ r ∧ j < n ∧ sign r i ≠ sign r j
  cover : ∀ i, i ∈ C ↔ A i ∨ ∃ j, A j ∧ E j i
  unique : C.Nodup

def Pass (T : Table) (f : Word → Bool) : Prop :=
  (∀ c, f (base T.r c) = c) ∧
  (∀ i, T.A i → f (one T.r i (!(sign T.r i))) = sign T.r i) ∧
  (∀ i j, T.E i j → f (two T.r i j (!(sign T.r i))) = !(sign T.r i))

def Works (T : Table) (gs : Net) : Prop :=
  legal T.n gs ∧ Pass T (fun x => run gs x T.r)

/-- Smaller times are later. A guard shares a time with all its active predecessors. -/
structure Order (T : Table) where
  depth : Nat
  time : Wire → Nat
  active : Wire → Prop
  side : Nat → Bool
  bounded : ∀ i ∈ T.C, time i < depth
  mandatory : ∀ i, T.A i → active i
  inside : ∀ i, active i → i ∈ T.C
  uniform : ∀ i, active i → side (time i) = sign T.r i
  arc : ∀ i j, T.E i j → active i →
    j ∈ T.C ∧ ((active j ∧ time j < time i) ∨ (¬active j ∧ time j = time i))

def Optimal (T : Table) (k : Nat) : Prop :=
  (∃ gs, Works T gs ∧ gs.length = k) ∧ ∀ gs, Works T gs → k ≤ gs.length

/-- The exact minimum in the test model after the two-weight reduction. -/
def Claim (T : Table) : Prop :=
  (Nonempty (Order T) → Optimal T T.C.length) ∧
  (¬Nonempty (Order T) → Optimal T (T.C.length + 1))
end Protect
