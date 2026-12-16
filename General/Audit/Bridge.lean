import Quartets
open Quartet
open scoped ComplexConjugate
namespace Audit
variable {k : ℕ}
-- Paper (1.1), in the repository's index order. false = a or p, true = b or q.
def support : IX (R k) (C k) → IX (R k) (C k) → Prop
  | .inl (g,false), .inl (h,false) => g = h
  | .inl (_,false), .inl (_,true) => False
  | .inl (g,true), .inl (h,_) => g = h
  | _, _ => True
lemma support_eq (r i : IX (R k) (C k)) : support r i ↔ Mask r i := by
  rcases r with (⟨g,b⟩|l) <;> rcases i with (⟨h,a⟩|j) <;>
    first | (cases b <;> cases a <;> simp [support,Mask]) | simp [support,Mask]
-- A nonzero core row makes proportionality equivalent to span dimension one.
def paperSpace (I : Finset (R k)) (U : Family k) : Prop :=
  Matrix.of U ∈ Matrix.unitaryGroup _ ℂ ∧
  (∀ r i, U r i ≠ 0 ↔ support r i) ∧
  ∀ g, (∃ z : ℂ, ∀ i : C k, U (t g true) (c i) = z * U (t g false) (c i)) ↔ g ∈ I
theorem space_eq (I : Finset (R k)) :
    paperSpace I = (Cell I : Family k → Prop) := by
  funext U
  apply propext
  unfold paperSpace
  simp only [support_eq]
  rw [← and_assoc, ← realizes_iff]
  apply and_congr_right
  intro u
  exact forall_congr' (fun g => iff_congr (u.line g) Iff.rfl)
def exact (I : Finset (R k)) (U : Family k) : Prop :=
  ∀ q : Rect k, (∃ r s i j, q = ({r,s},{i,j}) ∧ r ≠ s ∧ i ≠ j ∧
    (conj (U r i) * U r j * U s i * conj (U s j)).im = 0 ∧
    (conj (U r i) * U r j * U s i * conj (U s j)).re < 0) ↔
    ∃ g ∈ I, (∃ i : C k, q = ({t g false,t g true},{c i,t g false})) ∨
      (∃ l : C k, q = ({t g true,c l},{t g false,t g true}))
theorem exact_eq (I : Finset (R k)) :
    exact I = (Clean I : Family k → Prop) := by
  funext U
  apply propext
  apply forall_congr'
  intro q
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨g,h,(⟨i,e⟩|⟨i,e⟩)⟩
    · exact ⟨g,.inl i,h,e⟩
    · exact ⟨g,.inr i,h,e⟩
  · rintro ⟨g,(i|i),h,e⟩
    · exact ⟨g,h,.inl ⟨i,e⟩⟩
    · exact ⟨g,h,.inr ⟨i,e⟩⟩
theorem proposition33 (hk : 2 ≤ k) (I : Finset (R k)) (hi : I.Nonempty) :
    (∃ U, paperSpace I U ∧ exact I U) ∧
    IsOpen {U : {U // paperSpace I U} | exact I U.val} ∧
    Dense {U : {U // paperSpace I U} | exact I U.val} := by
  rw [space_eq, exact_eq]
  exact (general k hk).2.2.2.1 I hi
#print axioms proposition33
theorem fixedBlock (hk : 2 ≤ k) (I : Finset (R k)) (U : Family k)
    (h : paperSpace I U) (O : Set (Family k)) (o : IsOpen O) (m : U ∈ O) :
    ∃ V ∈ O, paperSpace I V ∧ exact I V ∧
      ∀ g b f a, V (t g b) (t f a) = U (t g b) (t f a) := by
  rw [space_eq] at h
  rw [space_eq, exact_eq]
  exact improve (by simpa [R] using hk) (by simp [C]; omega) h o m
#print axioms fixedBlock
end Audit
