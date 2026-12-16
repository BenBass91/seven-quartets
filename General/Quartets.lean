import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Data.Fintype.Pi
/-!
# Selecting negative real quartets, 14 December 2026

The main statement is Quartet.general. It is quantified over natural k ≥ 2.
The proof is over Mathlib complex numbers. No certificate data are inputs.
Both shores use (G × Bool) ⊕ D. On rows the two Boolean values denote a,b
and D indexes the bottom rows. On columns they denote p,q and D indexes
the core. Thus the tail columns come first here. Indices start at zero.

The stratum theorem uses local two-coordinate rotations and the finite
intersection of relatively open dense conditions. This avoids any
unproved continuation principle. Look for open_dense and phase_test.
-/

/-! ## 1. Exact support, row Gram identities, duality and oriented quartets -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

abbrev IX (G D : Type) := (G × Bool) ⊕ D
abbrev Mat (G D : Type) := IX G D → IX G D → ℂ
abbrev t (g : G) (b : Bool) : IX G D := .inl (g,b)
abbrev c (i : D) : IX G D := .inr i

def flip : IX G D ≃ IX G D :=
  ⟨Sum.map (fun x => (x.1, !x.2)) id, Sum.map (fun x => (x.1, !x.2)) id,
   by rintro (⟨_,_⟩|_) <;> simp, by rintro (⟨_,_⟩|_) <;> simp⟩

@[simp] theorem flip_t (g : G) (b : Bool) :
    flip (t g b : IX G D) = t g (!b) := rfl
@[simp] theorem flip_c (i : D) : flip (c i : IX G D) = c i := rfl
@[simp] theorem flip_flip (i : IX G D) : flip (flip i) = i := flip.left_inv i

def dual (U : Mat G D) : Mat G D := fun i j => U (flip j) (flip i)
@[simp] lemma dual_dual (U : Mat G D) : dual (dual U) = U := by
  funext r i; simp [dual]

def gram {I : Type} [Fintype I] (x y : I → ℂ) := ∑ i, conj (x i) * y i
def Uni {I : Type} [Fintype I] [DecidableEq I] (U : I → I → ℂ) :=
  ∀ i j, gram (U i) (U j) = if i = j then 1 else 0

lemma Uni.cols {I : Type} [Fintype I] [DecidableEq I] {U : I → I → ℂ} (h : Uni U) :
    Uni (fun i j => U j i) := by
  let A : Matrix I I ℂ := Matrix.of U
  have a : A * Aᴴ = 1 := by
    ext i j
    simpa [A, Matrix.mul_apply, Matrix.one_apply, gram, mul_comm, eq_comm] using h j i
  have b := Matrix.mul_eq_one_comm.mp a
  intro i j
  simpa [A, Matrix.mul_apply, Matrix.one_apply, gram] using congrArg (fun M => M i j) b

lemma Uni.dual {U : Mat G D} (h : Uni U) : Uni (Quartet.dual U) := by
  intro i j
  have e := flip.sum_comp (fun l => conj (U l (flip i)) * U l (flip j))
  unfold gram Quartet.dual
  rw [e, ← gram, show gram (fun l => U l (flip i)) (fun l => U l (flip j)) = _ from h.cols (flip i) (flip j)]
  simp

def Mask (i j : IX G D) : Prop :=
  match i,j with
  | .inl (g,b), .inl (h,a) => g = h ∧ (b = true ∨ a = false)
  | _, _ => True

lemma mask_dual (i j : IX G D) : Mask (flip j) (flip i) ↔ Mask i j := by
  rcases i with (⟨g,b⟩|i) <;> rcases j with (⟨h,a⟩|j) <;>
    simp [Mask, flip]
  grind

structure Frame (U : Mat G D) : Prop where
  uni : Uni U
  pattern : ∀ g b h a, U (t g b) (t h a) ≠ 0 ↔ g = h ∧ (b = true ∨ a = false)

structure Realizes (U : Mat G D) : Prop extends Frame U where
  exactMask : ∀ r i, U r i ≠ 0 ↔ Mask r i

lemma Frame.dual {U : Mat G D} (h : Frame U) : Frame (Quartet.dual U) := by
  refine ⟨h.uni.dual, ?_⟩
  intro g b f a
  cases b <;> cases a <;> simp [Quartet.dual, h.pattern] <;> grind

lemma Realizes.dual {U : Mat G D} (h : Realizes U) : Realizes (Quartet.dual U) :=
  ⟨h.toFrame.dual, fun i j => (h.exactMask _ _).trans (mask_dual i j)⟩
lemma Realizes.core {U : Mat G D} (h : Realizes U) (r : IX G D) (i : D) :
    U r (c i) ≠ 0 := (h.exactMask _ _).mpr (by cases r <;> simp [Mask])
lemma Realizes.bottom {U : Mat G D} (h : Realizes U) (r : D) (i : IX G D) :
    U (c r) i ≠ 0 := (h.exactMask _ _).mpr (by simp [Mask])

abbrev al (U : Mat G D) (g : G) := U (t g false) (t g false)
abbrev be (U : Mat G D) (g : G) := U (t g true) (t g false)
abbrev ga (U : Mat G D) (g : G) := U (t g true) (t g true)
variable {U : Mat G D}

lemma Frame.an (h : Frame U) (g : G) : al U g ≠ 0 := (h.pattern ..).mpr (by simp)
lemma Frame.bn (h : Frame U) (g : G) : be U g ≠ 0 := (h.pattern ..).mpr (by simp)
lemma Frame.gn (h : Frame U) (g : G) : ga U g ≠ 0 := (h.pattern ..).mpr (by simp)
lemma Frame.az (h : Frame U) (g : G) : U (t g false) (t g true) = 0 := by
  by_contra H; simpa using (h.pattern ..).mp H
lemma Frame.zero (h : Frame U) {g f : G} (ne : g ≠ f) (b a : Bool) :
    U (t g b) (t f a) = 0 := by
  by_contra H; exact ne ((h.pattern ..).mp H).1

def part (U : Mat G D) (r : IX G D) : D → ℂ := fun i => U r (c i)
lemma Frame.split (h : Frame U) (g : G) (b : Bool) (s : IX G D) :
    conj (U (t g b) (t g true)) * U s (t g true) +
    conj (U (t g b) (t g false)) * U s (t g false) +
    gram (part U (t g b)) (part U s) = if t g b = s then 1 else 0 := by
  have a := h.uni (t g b) s
  unfold gram at *
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_eq_single g] at a
  · simpa only [Fintype.sum_bool,t,c,part] using a
  · intro f _ ne
    rw [Fintype.sum_bool]
    change conj (U (t g b) (t f true)) * _ + conj (U (t g b) (t f false)) * _ = _
    simp only [h.zero (Ne.symm ne), map_zero, zero_mul, add_zero]
  · simp

def Delta (U : Mat G D) (g : G) : ℂ :=
  (1 - conj (al U g) * al U g) * (1 - conj (ga U g) * ga U g) - conj (be U g) * be U g
@[simp] lemma dual_delta (U : Mat G D) (g : G) : Delta (dual U) g = Delta U g := by
  simp [Delta,al,ga,be,dual,mul_comm]

def W (U : Mat G D) (r s i j : IX G D) := conj (U r i) * U r j * U s i * conj (U s j)
def Neg (z : ℂ) := z.im = 0 ∧ z.re < 0
def Hit (U : Mat G D) (r s i j : IX G D) :=
  r ≠ s ∧ i ≠ j ∧ Neg (W U r s i j)

lemma Neg.nz {z : ℂ} (h : Neg z) : z ≠ 0 := by
  intro E; simp [E,Neg] at h
@[simp] lemma neg_conj (z : ℂ) : Neg (conj z) ↔ Neg z := by simp [Neg]
lemma Hit.rows {r s i j} (H : Hit U r s i j) : Hit U s r i j := by
  exact ⟨H.1.symm,H.2.1, by rw [show W U s r i j = conj (W U r s i j) by simp [W]; ring, neg_conj]; exact H.2.2⟩
lemma Hit.cols {r s i j} (H : Hit U r s i j) : Hit U r s j i := by
  exact ⟨H.1,H.2.1.symm, by rw [show W U r s j i = conj (W U r s i j) by simp [W]; ring, neg_conj]; exact H.2.2⟩
lemma Hit.dual {r s i j} (H : Hit U r s i j) :
    Hit (Quartet.dual U) (flip i) (flip j) (flip r) (flip s) := by
  refine ⟨flip.injective.ne H.2.1,flip.injective.ne H.1,?_⟩
  rw [show W (Quartet.dual U) (flip i) (flip j) (flip r) (flip s) = W U r s i j by
    simp only [W,Quartet.dual,flip_flip]; ring]
  exact H.2.2
end Quartet
end

/-! ## 2. The dimension obstruction and the primary group of negative products -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

variable {U : Mat G D}
def dep (x y : D → ℂ) := ∃ z : ℂ, ∀ i, y i = z * x i
lemma gram_symm (x y : D → ℂ) : gram y x = conj (gram x y) := by
  simp [gram, map_sum, mul_comm]
lemma gram_zero (x : D → ℂ) (h : gram x x = 0) : ∀ i, x i = 0 := by
  have H : ∑ i, Complex.normSq (x i) = 0 := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,gram] using h
  intro i
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (x i))).mp H i (mem_univ i))
lemma gram_l (x y : D → ℂ) {a : ℂ} (h : ∀ i, y i = a * x i) (z : D → ℂ) :
    gram y z = conj a * gram x z := by
  simp only [gram,h,map_mul,mul_assoc,mul_sum]
lemma dep_det (x y : D → ℂ) (hx : gram x x ≠ 0) :
    dep x y ↔ gram x x * gram y y - gram x y * gram y x = 0 := by
  constructor
  · rintro ⟨a,ha⟩
    rw [gram_l x y ha y,gram_l x y ha x]; ring
  · intro h
    let w := fun i => gram x x * y i - gram x y * x i
    have eq (z : D → ℂ) : gram z w = gram x x * gram z y - gram x y * gram z x := by
      simp only [gram,w,mul_sub,sum_sub_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    have hxw : gram x w = 0 := by rw [eq]; ring
    have hyw : gram y w = 0 := by rwa [eq]
    have hw : gram w w = 0 := by
      rw [eq,gram_symm y w,gram_symm x w,hxw,hyw]; simp
    refine ⟨gram x y / gram x x,fun i => ?_⟩
    have p : gram x x * y i - gram x y * x i = 0 := gram_zero w hw i
    field_simp
    linear_combination p

abbrev A (U : Mat G D) (g : G) := part U (t g false)
abbrev B (U : Mat G D) (g : G) := part U (t g true)
lemma Frame.pair (h : Frame U) (g : G) :
    gram (A U g) (A U g) = 1 - conj (al U g) * al U g ∧
    gram (A U g) (B U g) = -(conj (al U g) * be U g) ∧
    gram (B U g) (B U g) = 1 - conj (be U g) * be U g - conj (ga U g) * ga U g := by
  have e := h.split g false (t g false)
  have f := h.split g false (t g true)
  have z := h.split g true (t g true)
  simp only [h.az,map_zero,zero_mul,zero_add,if_true] at e f z
  rw [if_neg (by simp [t])] at f
  refine ⟨?_,?_,?_⟩
  · exact eq_sub_of_add_eq' e
  · exact eq_neg_of_add_eq_zero_right f
  · unfold B be ga
    linear_combination z

lemma Frame.aa (h : Frame U) (g : G) : gram (A U g) (A U g) ≠ 0 := by
  intro eq
  have a := (h.pair g).2.1
  have e : gram (A U g) (B U g) = 0 := by simp [gram,gram_zero _ eq]
  rw [e] at a
  exact (neg_ne_zero.mpr (mul_ne_zero (by simpa using h.an g : conj (al U g) ≠ 0) (h.bn g))) a.symm

lemma Frame.det (h : Frame U) (g : G) :
    gram (A U g) (A U g) * gram (B U g) (B U g) -
    gram (A U g) (B U g) * gram (B U g) (A U g) = Delta U g := by
  obtain ⟨a,b,f⟩ := h.pair g
  rw [gram_symm (A U g) (B U g), a,b,f]
  simp only [Delta,map_neg,map_mul,starRingEnd_self_apply]
  ring

lemma Frame.line (h : Frame U) (g : G) : dep (A U g) (B U g) ↔ Delta U g = 0 := by
  rw [dep_det _ _ (h.aa g),h.det]

lemma gram_cross (h : Frame U) {g f : G} (ne : g ≠ f) (b a : Bool) :
    gram (part U (t g b)) (part U (t f a)) = 0 := by
  have e := h.split g b (t f a)
  simp only [h.zero (Ne.symm ne),mul_zero,zero_add] at e
  simpa [t,ne] using e

/-- If all two-row restrictions were independent, their orthogonality across
    groups would give 2|G| independent vectors in only |D| coordinates. -/
lemma some_line (h : Frame U) (dim : Fintype.card D < Fintype.card G * 2) :
    ∃ g, Delta U g = 0 := by
  by_contra! hn
  let v : G × Bool → D → ℂ := fun x => part U (.inl x)
  have lin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro a eq
    have proj (g : G) (b : Bool) :
        a (g,true) * gram (v (g,b)) (B U g) + a (g,false) * gram (v (g,b)) (A U g) = 0 := by
      have all : (∑ j, a j * gram (v (g,b)) (v j)) = 0 := by
        calc
          _ = gram (v (g,b)) (∑ j, a j • v j) := by
            unfold gram
            simp only [sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
            rw [sum_comm]
            apply sum_congr rfl; intro i _
            apply sum_congr rfl; intro j _
            ring
          _ = 0 := by rw [eq]; simp [gram]
      rw [Fintype.sum_prod_type,sum_eq_single g] at all
      · rw [Fintype.sum_bool] at all; exact all
      · intro f _ ne
        apply sum_eq_zero; intro y _
        rw [show gram (v (g,b)) (v (f,y)) = 0 from gram_cross h (Ne.symm ne) b y,mul_zero]
      · simp
    rintro ⟨g,b⟩
    have x := proj g false
    have y := proj g true
    change a _ * gram (A U g) _ + a _ * gram (A U g) _ = 0 at x
    change a _ * gram (B U g) _ + a _ * gram (B U g) _ = 0 at y
    apply (mul_eq_zero.mp (show a (g,b) * Delta U g = 0 from ?_)).resolve_right (hn g)
    rw [← h.det]
    cases b
    · linear_combination gram (B U g) (B U g) * x - gram (A U g) (B U g) * y
    · linear_combination gram (A U g) (A U g) * y - gram (B U g) (A U g) * x
  have q := lin.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_prod,Fintype.card_bool] at q
  exact (not_le.mpr dim) q

lemma primary (h : Realizes U) {g : G} (eq : Delta U g = 0) (i : D) :
    Hit U (t g false) (t g true) (c i) (t g false) := by
  obtain ⟨a,ha⟩ := (h.line g).mpr eq
  have u : a ≠ 0 := by
    intro e
    have p := ha i
    rw [e,zero_mul] at p
    exact h.core _ _ p
  have q := gram_l _ _ ha (A U g)
  rw [gram_symm (A U g) (B U g),(h.pair g).2.1] at q
  simp only [map_neg,map_mul,starRingEnd_self_apply] at q
  have e : W U (t g false) (t g true) (c i) (t g false) =
      - ↑(Complex.normSq a * Complex.normSq (A U g i) * ∑ j, Complex.normSq (A U g j)) := by
    change conj (A U g i) * al U g * B U g i * conj (be U g) = _
    rw [ha]
    simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
    unfold gram at q
    linear_combination -(a * conj (A U g i) * A U g i) * q
  have nn (j : D) := Complex.normSq_pos.mpr (show A U g j ≠ 0 from h.core _ _)
  haveI : Nonempty D := ⟨i⟩
  have ps := sum_pos (s:=univ) (fun j _ => nn j) univ_nonempty
  refine ⟨by simp [t],by simp [c,t],?_⟩
  rw [e]
  simpa [Neg] using (mul_pos (mul_pos (Complex.normSq_pos.mpr u) (nn i)) ps)

end Quartet
end

/-! ## 3. Small unitary motions and the local rigidity of a real quartet -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

/- A complex plane rotation on any two free columns. -/
def den (z : ℂ) : ℂ := ↑(Real.sqrt (1 + Complex.normSq z))
@[simp] lemma den_zero : den 0 = 1 := by simp [den]
@[simp] lemma den_bar (z : ℂ) : conj (den z) = den z := by simp [den]
lemma den_sq (z : ℂ) : den z ^ 2 = 1 + conj z * z := by
  rw [den, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [Complex.normSq_nonneg z])]
  simp [Complex.normSq_eq_conj_mul_self]
lemma den_ne (z : ℂ) : den z ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg z])))

def mix {I : Type} [DecidableEq I] (U : I → I → ℂ) (i l : I) (z : ℂ) : I → I → ℂ :=
  fun r u => if u = i then (U r i + z * U r l) / den z
    else if u = l then (U r l - conj z * U r i) / den z else U r u

section Mix
variable {I : Type} [DecidableEq I] {U : I → I → ℂ} {i l m : I}
@[simp] lemma mix_first (z : ℂ) : mix U i l z m i = (U m i + z * U m l) / den z := if_pos rfl
lemma mix_away (z : ℂ) (h : m ≠ i) (g : m ≠ l) (r : I) : mix U i l z r m = U r m := by
  simp [mix,h,g]
lemma mix_zero (U : I → I → ℂ) (i l : I) : mix U i l 0 = U := by
  funext r j
  by_cases e : j = i
  · subst j; simp
  by_cases f : j = l
  · subst j; simp [mix,e]
  exact mix_away _ e f _
lemma mix_cont (U : I → I → ℂ) (i l : I) : Continuous (mix U i l) := by
  have a : Continuous den := by unfold den; fun_prop
  apply continuous_pi; intro r
  apply continuous_pi; intro j
  unfold mix
  split
  · exact Continuous.div (by fun_prop) a den_ne
  split
  · exact Continuous.div (by fun_prop) a den_ne
  exact continuous_const

lemma mix_uni [Fintype I] (h : Uni U) (ne : i ≠ l) (z : ℂ) : Uni (mix U i l z) := by
  intro r s
  rw [← h r s]
  let w (V : I → I → ℂ) (j : I) := conj (V r j) * V s j
  have split (V : I → I → ℂ) : gram (V r) (V s) =
      (∑ j ∈ (univ.erase i).erase l, w V j) + (w V l + w V i) := by
    rw [sum_erase_eq_sub (by simp [ne.symm] : l ∈ (univ.erase i)),
        sum_erase_eq_sub (mem_univ i)]
    unfold gram w
    ring
  rw [split,split U]
  congr 1
  · apply sum_congr rfl; intro j hj
    obtain ⟨jl,ji,_⟩ := by simpa only [mem_erase] using hj
    simp only [w,mix_away z ji jl]
  · have n := den_ne z
    simp only [w,mix,if_true,if_neg ne.symm,map_div₀,den_bar,map_sub,map_mul,
      starRingEnd_self_apply,map_add]
    field_simp
    rw [den_sq]
    ring
end Mix

/- If a cross product stays real throughout a neighborhood, compare z, -z,
   iz and -iz. No analytic continuation or numerical tolerance is needed. -/
lemma phase_test (x y a b C : ℂ) (hC : C ≠ 0) (hx : x ≠ 0)
    (hz : ∀ᶠ z : ℂ in 𝓝 0,
       conj (conj (x+z*a) * (y+z*b) * C) = conj (x+z*a) * (y+z*b) * C) :
    x*b = a*y := by
  let P := conj x * b * C - a * conj y * conj C
  let Q := conj a * y * C - x * conj b * conj C
  have e : ∀ᶠ z : ℂ in 𝓝 0, z * P + conj z * Q = 0 := by
    have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    filter_upwards [hz,hn.eventually hz] with z p q
    simp only [map_add,map_mul,map_neg,starRingEnd_self_apply] at p q
    unfold P Q
    linear_combination (q-p) / 2
  have hi : Tendsto (fun z : ℂ => Complex.I * z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id' : Continuous (fun z : ℂ => Complex.I * z)).tendsto 0
  have ne : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,n,p,q⟩ := (ne.and ((e.and (hi.eventually e)).filter_mono nhdsWithin_le_nhds)).exists
  simp only [map_mul, Complex.conj_I] at q
  have pp : P = 0 := by
    have u : Complex.I * z * P = 0 := by linear_combination (Complex.I*p+q)/2
    exact (mul_eq_zero.mp u).resolve_left (mul_ne_zero Complex.I_ne_zero n)
  have init := hz.self_of_nhds
  simp only [zero_mul,add_zero,map_mul,starRingEnd_self_apply] at init
  unfold P at pp
  apply mul_left_cancel₀ (mul_ne_zero (show conj x ≠ 0 by simpa using hx) hC)
  linear_combination x*pp + a*init

variable {U : Mat G D}
def Same (U V : Mat G D) : Prop := ∀ g b f a, V (t g b) (t f a) = U (t g b) (t f a)
lemma Same.delta {V : Mat G D} (q : Same U V) (g : G) : Delta V g = Delta U g := by
  unfold Same at q
  simp only [Delta,al,ga,be,q]
lemma Same.dual {V : Mat G D} (q : Same U V) : Same (dual U) (dual V) :=
  fun _ _ _ _ => q _ _ _ _
lemma Same.frame {V : Mat G D} (q : Same U V) (h : Frame U) (v : Uni V) : Frame V := by
  refine ⟨v,?_⟩
  intro g b f a
  rw [q]; exact h.pattern _ _ _ _

def Loc (U : Mat G D) (p : Mat G D → Prop) :=
  ∀ᶠ V in 𝓝 U, Uni V → Same U V → p V
lemma dual_cont : Continuous (dual (G:=G) (D:=D)) := by unfold dual; fun_prop
lemma Loc.dualize {p : Mat G D → Prop} (h : Loc U p) :
    Loc (dual U) (fun V => p (dual V)) := by
  have e : Tendsto dual (𝓝 (dual U)) (𝓝 U) := by simpa using dual_cont.tendsto (dual U)
  filter_upwards [e.eventually h] with V a v s
  apply a v.dual
  simpa using s.dual
lemma Loc.mixCol {p : Mat G D → Prop} (h : Loc U p) (u : Frame U) {i l : D} (n : i ≠ l) :
    ∀ᶠ z : ℂ in 𝓝 0, p (mix U (c i) (c l) z) := by
  have e : Tendsto (mix U (c i) (c l)) (𝓝 0) (𝓝 U) := by
    simpa only [mix_zero] using (mix_cont U (c i) (c l)).tendsto 0
  filter_upwards [e.eventually h] with z a
  exact a (mix_uni u.uni (by simpa [c]) z) (fun _ _ _ _ => mix_away _ (by simp [t,c]) (by simp [t,c]) _)

/-- Keep one corner column fixed and mix the other with a third column.
    A persistent hit forces the corresponding two-by-two minor to vanish. -/
lemma Loc.minor (u : Realizes U) {r s j : IX G D} {i : D}
    (h : Loc U (fun V => Hit V r s (c i) j)) (l : D) (nl : c l ≠ j) :
    U r (c i) * U s (c l) = U r (c l) * U s (c i) := by
  by_cases n : i = l
  · rw [n]
  have p := h.self_of_nhds u.uni (fun _ _ _ _ => rfl)
  have e := p.2.2.nz
  let C := U r j * conj (U s j)
  have nc : C ≠ 0 := by
    intro f
    apply e
    unfold W
    change U r j * conj (U s j) = 0 at f
    linear_combination conj (U r (c i)) * U s (c i) * f
  apply phase_test _ _ _ _ C nc (u.core _ _)
  filter_upwards [h.mixCol u.toFrame n] with z a
  have y := Complex.conj_eq_iff_im.mpr a.2.2.1
  unfold W at y
  simp only [mix_first,mix_away z (Ne.symm p.2.1) (Ne.symm nl),map_div₀,den_bar,
    map_mul,starRingEnd_self_apply] at y
  have d := den_ne z
  field_simp at y
  unfold C
  simp only [map_mul,starRingEnd_self_apply]
  linear_combination y
end Quartet
end

/-! ## 4. Unordered squares and the classification of locally persistent hits -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

/-- Unordered on both shores. -/
abbrev Square (G D : Type) := Finset (IX G D) × Finset (IX G D)
def rect (r s i j : IX G D) : Square G D := ({r,s},{i,j})
lemma rect_row (r s i j : IX G D) : rect r s i j = rect s r i j := by
  simp [rect,Finset.pair_comm]
lemma rect_col (r s i j : IX G D) : rect r s i j = rect r s j i := by
  simp [rect,Finset.pair_comm]
def mark (g : G) : D ⊕ D → Square G D
  | .inl i => rect (t g false) (t g true) (c i) (t g false)
  | .inr i => rect (t g true) (c i) (t g false) (t g true)

def ForcedAt (U : Mat G D) (q : Square G D) := ∃ g e, Delta U g = 0 ∧ q = mark g e
def Hits (U : Mat G D) (q : Square G D) :=
  ∃ r s i j, q = rect r s i j ∧ Hit U r s i j

variable {U : Mat G D} {r s i j : IX G D}
lemma secondary (h : Realizes U) {g : G} (eq : Delta U g = 0) (l : D) :
    Hit U (t g true) (c l) (t g false) (t g true) := by
  have e := (primary h.dual (show Delta (dual U) g = 0 by rwa [dual_delta]) l).dual
  simpa using e.cols.rows

lemma forced_hits (h : Realizes U) {q} (f : ForcedAt U q) : Hits U q := by
  obtain ⟨g,i,eq,rfl⟩ := f
  cases i with
  | inl i => exact ⟨_,_,_,_,rfl,primary h eq i⟩
  | inr i => exact ⟨_,_,_,_,rfl,secondary h eq i⟩

def dsq (q : Square G D) : Square G D := (q.2.image flip,q.1.image flip)
lemma dsq_rect (r s i j : IX G D) :
    dsq (rect r s i j) = rect (flip i) (flip j) (flip r) (flip s) := by
  simp [rect,dsq]
lemma to_dual (h : ForcedAt U (rect r s i j)) :
    ForcedAt (dual U) (rect (flip i) (flip j) (flip r) (flip s)) := by
  obtain ⟨g,e,a,b⟩ := h
  refine ⟨g,e.swap,by rwa [dual_delta],?_⟩
  rw [← dsq_rect,b]
  cases e <;> simp only [mark,Sum.swap_inl,Sum.swap_inr,dsq_rect,flip_t,flip_c] <;> simp [rect,Finset.pair_comm]

def Stuck (U : Mat G D) (r s i j : IX G D) := Loc U (fun V => Hit V r s i j)
lemma Stuck.hit (h : Stuck U r s i j) (u : Frame U) : Hit U r s i j :=
  Filter.Eventually.self_of_nhds h u.uni (fun _ _ _ _ => rfl)
lemma Stuck.rows (h : Stuck U r s i j) : Stuck U s r i j := by
  filter_upwards [h] with V e a b; exact (e a b).rows
lemma Stuck.cols (h : Stuck U r s i j) : Stuck U r s j i := by
  filter_upwards [h] with V e a b; exact (e a b).cols
lemma Stuck.dual (h : Stuck U r s i j) :
    Stuck (Quartet.dual U) (flip i) (flip j) (flip r) (flip s) := by
  filter_upwards [Loc.dualize (p:=fun V => Hit V r s i j) h] with V e a b
  simpa using (e a b).dual

lemma Hit.nz (h : Hit U r s i j) :
    U r i ≠ 0 ∧ U r j ≠ 0 ∧ U s i ≠ 0 ∧ U s j ≠ 0 := by
  simpa [W,mul_ne_zero_iff,and_assoc] using h.2.2.nz

lemma minor_miss (h : Hit U r s i j) (m : U r i * U s j = U r j * U s i) : False := by
  have e : W U r s i j = (Complex.normSq (U r j * U s i) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self,← m]
    unfold W
    rw [map_mul]
    linear_combination -(conj (U r i)*conj (U s j))*m
  have y := h.2.2.2
  rw [e,Complex.ofReal_re] at y
  exact (Complex.normSq_nonneg _).not_gt y

/-- With two core columns, pivot twice against the same third coordinate. -/
lemma no_two_core (u : Realizes U) (d : 3 ≤ Fintype.card D) {x y : D}
    (h : Stuck U r s (c x) (c y)) : False := by
  have lt : #({x,y} : Finset D) < #(univ : Finset D) := by
    rw [card_univ]; have e := card_insert_le x ({y} : Finset D)
    rw [card_singleton] at e; omega
  obtain ⟨l,_,n⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert,mem_singleton,not_or] at n
  have a := Loc.minor u h l (by simpa [c] using n.2)
  have b := Loc.minor u h.cols l (by simpa [c] using n.1)
  apply minor_miss (h.hit u.toFrame)
  apply mul_left_cancel₀ (u.core r l)
  linear_combination U r (c y) * a - U r (c x) * b

lemma proportional (u : Realizes U) {x : D} {g : G} {b : Bool}
    (h : Stuck U r s (c x) (t g b)) : dep (part U r) (part U s) := by
  refine ⟨U s (c x) / U r (c x), fun l => ?_⟩
  have a := Loc.minor u h l (by simp [c,t])
  have n := u.core r x
  unfold part
  field_simp
  linear_combination a

/-- Another group's short row rules out a mixed proportionality. -/
lemma no_mixed (u : Realizes U) (k : 2 ≤ Fintype.card G)
    (g : G) (b : Bool) (l : D)
    (dep' : dep (part U (t g b)) (part U (c l))) : False := by
  obtain ⟨a,ha⟩ := dep'
  obtain ⟨f,_,ne⟩ := exists_mem_notMem_of_card_lt_card
    (s:={g}) (t:=(univ : Finset G)) (by rw [card_singleton,card_univ]; omega)
  simp only [mem_singleton] at ne
  have z := u.split f false (c l)
  have w : gram (part U (t f false)) (part U (c l)) = 0 := by
    rw [gram_symm,gram_l _ _ ha,gram_cross u.toFrame (Ne.symm ne),mul_zero,map_zero]
  rw [w,u.az,map_zero,zero_mul,zero_add,add_zero,if_neg (by simp [c,t])] at z
  exact mul_ne_zero (show conj (al U f) ≠ 0 by simpa using u.an f) (u.bottom l _) z

/-- One core and one tail column on two top rows force the indexed pair. -/
lemma narrow (u : Realizes U) {g f p : G} {a b e : Bool} {x : D}
    (h : Stuck U (t g a) (t f b) (c x) (t p e)) :
    ForcedAt U (rect (t g a) (t f b) (c x) (t p e)) := by
  have n := h.hit u.toFrame
  obtain ⟨rfl,qa⟩ := (u.pattern ..).mp n.nz.2.1
  obtain ⟨rfl,qb⟩ := (u.pattern ..).mp n.nz.2.2.2
  have ab : a ≠ b := fun q => n.1 (q ▸ rfl)
  cases a <;> cases b <;> simp_all only [Bool.false_eq_true, false_or, ne_eq, not_true_eq_false]
  · subst e; exact ⟨_,.inl x,(u.line _).mp (proportional u h),rfl⟩
  · subst e; rw [rect_row]; exact ⟨_,.inl x,(u.line _).mp (proportional u h.rows),rfl⟩

lemma core_stuck (u : Realizes U) (k : 2 ≤ Fintype.card G) (d : 3 ≤ Fintype.card D)
    {x : D} (h : Stuck U r s (c x) j) : ForcedAt U (rect r s (c x) j) := by
  rcases j with ⟨p,e⟩|y
  · rcases r with ⟨g,a⟩|l <;> rcases s with ⟨f,b⟩|m
    · exact narrow u h
    · exact (no_mixed u k g a m (proportional u h)).elim
    · exact (no_mixed u k f b l (proportional u h.rows)).elim
    · exact (no_two_core u.dual d (x:=l) (y:=m) h.dual).elim
  · exact (no_two_core u d (y:=y) h).elim

lemma tail_only (u : Realizes U) {a b e v : Bool} {g f p q : G}
    (h : Hit U (t g a) (t f b) (t p e) (t q v)) : False := by
  obtain ⟨x,y,z,w⟩ := h.nz
  have h1 := (u.pattern ..).mp x
  have h2 := (u.pattern ..).mp y
  have h3 := (u.pattern ..).mp z
  have h4 := (u.pattern ..).mp w
  obtain ⟨nr,nc,_⟩ := h
  unfold t at nr nc
  grind

lemma stuck_forced (u : Realizes U) (k : 2 ≤ Fintype.card G) (d : 3 ≤ Fintype.card D)
    (h : Stuck U r s i j) : ForcedAt U (rect r s i j) := by
  rcases i with ⟨p,e⟩|x
  · rcases j with ⟨q,v⟩|y
    · rcases r with ⟨g,a⟩|l
      · rcases s with ⟨f,b⟩|m
        · exact (tail_only u (h.hit u.toFrame)).elim
        · rw [rect_row]
          simpa using to_dual (core_stuck u.dual k d (x:=m) h.rows.dual)
      · simpa using to_dual (core_stuck u.dual k d (x:=l) h.dual)
    · rw [rect_col]; exact core_stuck u k d (x:=y) h.cols
  · exact core_stuck u k d (x:=x) h

end Quartet
end

/-! ## 5. Finite intersections and filling all required entries -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

variable {U V : Mat G D}

lemma Same.trans {X : Mat G D} (h : Same U V) (e : Same V X) : Same U X :=
  fun _ _ _ _ => (e ..).trans (h ..)
lemma Same.forced (h : Same U V) (q : Square G D) : ForcedAt V q ↔ ForcedAt U q := by
  simp only [ForcedAt,h.delta]

lemma Loc.both {p q : Mat G D → Prop} (a : Loc U p) (b : Loc U q) :
    Loc U (fun X => p X ∧ q X) := by
  filter_upwards [a,b] with X x y u s
  exact ⟨x u s,y u s⟩

/-- The finite intersection argument is carried out inside each fixed tail block. -/
lemma refineAll {I : Type} [Fintype I] (S : Mat G D → Prop) (P : I → Mat G D → Prop)
    (stable : ∀ X, S X → Loc X S)
    (keep : ∀ i X, S X → P i X → Loc X (P i))
    (move : ∀ i X, S X → ¬ Loc X (fun Y => ¬ P i Y))
    (u : S U) {O : Set (Mat G D)} (o : IsOpen O) (inO : U ∈ O) :
    ∃ X ∈ O, S X ∧ ∀ i, P i X := by
  classical
  suffices ∀ L : Finset I, ∃ X ∈ O, S X ∧ ∀ i ∈ L, P i X by simpa using this univ
  intro L
  induction L using Finset.induction_on with
  | empty => exact ⟨U,inO,u,by simp⟩
  | @insert i L _ ih =>
    obtain ⟨X,m,s,b⟩ := ih
    by_contra none
    apply move i X s
    have old : ∀ᶠ Y in 𝓝 X, ∀ j : ↥L, Uni Y → Same X Y → P j.val Y :=
      eventually_all.mpr (fun j => keep j X s (b j j.property))
    filter_upwards [o.mem_nhds m,stable X s,old] with Y y v q w f z
    apply none
    refine ⟨Y,y,v w f,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|a
    · exact z
    · exact q ⟨j,a⟩ w f

/-- Before filling the pattern every row must already meet the core. -/
lemma Frame.has_core (h : Frame U) (r : IX G D) : ∃ i, U r (c i) ≠ 0 := by
  by_contra! zero
  have all (s) : gram (part U s) (part U r) = 0 := by simp [gram,part,zero]
  rcases r with ⟨g,b⟩|l
  · have z := (h.pair g).2.1
    have n : -(conj (al U g) * be U g) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (by simpa using h.an g : conj (al U g) ≠ 0) (h.bn g))
    apply n; rw [← z]
    cases b
    · rw [gram_symm,all,map_zero]
    · exact all _
  · have p (g : G) : U (c l) (t g false) = 0 := by
      have e := h.split g false (c l)
      rw [h.az,map_zero,zero_mul,zero_add,all,add_zero,if_neg (by simp [t,c])] at e
      exact (mul_eq_zero.mp e).resolve_left (by simpa using h.an g)
    have q (g : G) : U (c l) (t g true) = 0 := by
      have e := h.split g true (c l)
      rw [p,mul_zero,add_zero,all,add_zero,if_neg (by simp [t,c])] at e
      exact (mul_eq_zero.mp e).resolve_left (by simpa using h.gn g)
    have z (i : IX G D) : U (c l) i = 0 := by
      rcases i with ⟨g,_|_⟩|x
      · exact p g
      · exact q g
      · exact zero x
    simpa [gram,z] using h.uni (c l) (c l)

lemma Frame.core_move (h : Frame U) (r : IX G D) (i : D) :
    ¬ Loc U (fun V => V r (c i) = 0) := by
  intro l
  have atU := l.self_of_nhds h.uni (fun _ _ _ _ => rfl)
  obtain ⟨j,ne⟩ := h.has_core r
  have diff : i ≠ j := by rintro rfl; exact ne atU
  have ev := l.mixCol h diff
  have nn : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,n,e⟩ := (nn.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  rw [mix_first,atU,zero_add] at e
  exact div_ne_zero (mul_ne_zero n ne) (den_ne z) e

lemma Frame.entry_move (h : Frame U) (r i : IX G D) (m : Mask r i) :
    ¬ Loc U (fun V => V r i = 0) := by
  rcases i with ⟨g,b⟩|i
  · rcases r with ⟨f,a⟩|l
    · intro p
      exact ((h.pattern f a g b).mpr m) (p.self_of_nhds h.uni (fun _ _ _ _ => rfl))
    · intro p
      exact h.dual.core_move (t g (!b)) l (by
        have e := p.dualize
        simpa [Loc,dual,c,t,flip] using e)
  · exact h.core_move r i

lemma fill (h : Frame U) : ∃ V, Realizes V ∧ Same U V := by
  let S := fun V => Frame V ∧ Same U V
  let P := fun (x : IX G D × IX G D) (V : Mat G D) => Mask x.1 x.2 → V x.1 x.2 ≠ 0
  have stable (X) (x : S X) : Loc X S := by
    exact Eventually.of_forall (fun Y v s => ⟨s.frame x.1 v,x.2.trans s⟩)
  have keep (i X) (_ : S X) (b : P i X) : Loc X (P i) := by
    by_cases m : Mask i.1 i.2
    · have e : Continuous (fun V : Mat G D => V i.1 i.2) := by fun_prop
      filter_upwards [e.continuousAt.eventually_ne (b m)] with V n _ _ _
      exact n
    · exact Eventually.of_forall (fun _ _ _ a => (m a).elim)
  have move (i X) (x : S X) : ¬ Loc X (fun Y => ¬ P i Y) := by
    intro bad
    have badX := bad.self_of_nhds x.1.uni (fun _ _ _ _ => rfl)
    have m : Mask i.1 i.2 := by by_contra no; exact badX (fun e => (no e).elim)
    apply x.1.entry_move _ _ m
    filter_upwards [bad] with Y a v s
    by_contra n; exact a v s (fun _ => n)
  obtain ⟨V,_,⟨v,s⟩,p⟩ := refineAll S P stable keep move (U:=U)
    ⟨h,fun _ _ _ _ => rfl⟩ isOpen_univ trivial
  refine ⟨V,⟨v,fun i j => ⟨?_,p (i,j)⟩⟩,s⟩
  intro n
  rcases i with ⟨g,b⟩|i <;> rcases j with ⟨f,a⟩|j
  · exact (v.pattern ..).mp n
  all_goals trivial

lemma Realizes.stable (h : Realizes U) : Loc U Realizes := by
  have e : ∀ᶠ X in 𝓝 U, ∀ i j, Mask i j → X i j ≠ 0 := by
    simp only [eventually_all]
    intro i j a
    exact (show Continuous (fun X : Mat G D => X i j) by fun_prop).continuousAt.eventually_ne
      ((h.exactMask i j).mpr a)
  filter_upwards [e] with V v w s
  refine ⟨s.frame h.toFrame w,fun i j => ⟨?_,v i j⟩⟩
  intro n
  rcases i with ⟨g,b⟩|i <;> rcases j with ⟨f,a⟩|j
  · exact ((s.frame h.toFrame w).pattern ..).mp n
  all_goals trivial
end Quartet
end

/-! ## 6. Proposition 3.3, relative openness and density on a fixed stratum -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

variable {U V : Mat G D}

def On (I : Finset G) (U : Mat G D) := ∀ g, Delta U g = 0 ↔ g ∈ I
def Expected (I : Finset G) (q : Square G D) := ∃ g e, g ∈ I ∧ q = mark g e
abbrev Cell (I : Finset G) (U : Mat G D) := Realizes U ∧ On I U
def Clean (I : Finset G) (U : Mat G D) :=
  ∀ q, Hits U q ↔ Expected I q

lemma Same.on_iff {I : Finset G} (h : Same U V) : On I V ↔ On I U := by
  simp only [On,h.delta]
lemma On.forced {I : Finset G} (u : On I U) (q : Square G D) :
    ForcedAt U q ↔ Expected I q := by simp only [ForcedAt,Expected,u _]

/-- A miss is stable relative to an exact support, even on a positive real product. -/
lemma persists {r s i j : IX G D} (u : Realizes U) (h : ¬ Hit U r s i j) :
    ∀ᶠ V in 𝓝 U, Realizes V → ¬ Hit V r s i j := by
  have co : Continuous (fun X : Mat G D => W X r s i j) := by unfold W; fun_prop
  by_cases e : W U r s i j = 0
  · refine Eventually.of_forall fun V v hv => ?_
    have tr (a b) : V a b ≠ 0 → U a b ≠ 0 :=
      fun n => (u.exactMask a b).mpr ((v.exactMask a b).mp n)
    obtain ⟨a,b,d,f⟩ := hv.nz
    exact (show W U r s i j ≠ 0 by
      simp [W,tr _ _ a,tr _ _ b,tr _ _ d,tr _ _ f]) e
  by_cases a : r = s
  · exact Eventually.of_forall (fun _ _ p => p.1 a)
  by_cases b : i = j
  · exact Eventually.of_forall (fun _ _ p => p.2.1 b)
  by_cases y : (W U r s i j).im = 0
  · have x : (W U r s i j).re ≠ 0 := fun f => e (Complex.ext f y)
    have x' : 0 < (W U r s i j).re :=
      lt_of_le_of_ne (le_of_not_gt (fun p => h ⟨a,b,y,p⟩)) (Ne.symm x)
    have z : ∀ᶠ V in 𝓝 U, 0 < (W V r s i j).re :=
      continuousAt_const.eventually_lt (Complex.continuous_re.comp co).continuousAt x'
    filter_upwards [z] with _ f _ g
    exact (not_lt_of_ge (le_of_lt f)) g.2.2.2
  · filter_upwards [(Complex.continuous_im.comp co).continuousAt.eventually_ne y] with _ f _ g
    exact f g.2.2.1

lemma clean_iff {I : Finset G} (h : Cell I U) : Clean I U ↔
    ∀ r s i j, Hit U r s i j → Expected I (rect r s i j) := by
  constructor
  · intro p r s i j z
    exact (p _).mp ⟨r,s,i,j,rfl,z⟩
  · intro p q
    refine ⟨?_,fun e => forced_hits h.1 ((h.2.forced _).mpr e)⟩
    rintro ⟨r,s,i,j,rfl,v⟩
    exact p r s i j v

/-- The approximation even keeps the entire top tail block fixed. -/
lemma improve (k : 2 ≤ Fintype.card G) (d : 3 ≤ Fintype.card D)
    {I : Finset G} (h : Cell I U) {O : Set (Mat G D)} (o : IsOpen O) (m : U ∈ O) :
    ∃ V ∈ O, Cell I V ∧ Clean I V ∧ Same U V := by
  let S := fun V => Cell I V ∧ Same U V
  let P := fun (x : IX G D × IX G D × IX G D × IX G D) (V : Mat G D) =>
    Hit V x.1 x.2.1 x.2.2.1 x.2.2.2 → Expected I (rect x.1 x.2.1 x.2.2.1 x.2.2.2)
  have stable (X) (a : S X) : Loc X S := by
    filter_upwards [a.1.1.stable] with V v u s
    exact ⟨⟨v u s,s.on_iff.mpr a.1.2⟩,a.2.trans s⟩
  have keep (x X) (a : S X) (p : P x X) : Loc X (P x) := by
    by_cases e : Hit X x.1 x.2.1 x.2.2.1 x.2.2.2
    · exact Eventually.of_forall (fun _ _ _ _ => p e)
    filter_upwards [a.1.1.stable,persists a.1.1 e] with V v y u s z
    exact (y (v u s) z).elim
  have move (x X) (a : S X) : ¬ Loc X (fun Y => ¬ P x Y) := by
    intro bad
    have e : Stuck X x.1 x.2.1 x.2.2.1 x.2.2.2 := by
      filter_upwards [bad] with V v u s
      by_contra f; exact v u s (fun z => (f z).elim)
    have q := (a.1.2.forced _).mp (stuck_forced a.1.1 k d e)
    exact bad.self_of_nhds a.1.1.uni (fun _ _ _ _ => rfl) (fun _ => q)
  obtain ⟨V,y,⟨v,s⟩,p⟩ := refineAll S P stable keep move (U:=U)
    ⟨h,fun _ _ _ _ => rfl⟩ o m
  exact ⟨V,y,v,(clean_iff v).mpr (fun r s i j => p (r,s,i,j)),s⟩

/-- Proposition 3.3. Topology is the finite product topology on complex entries,
    restricted to the exact unitary support and the prescribed set of lines. -/
theorem open_dense (k : 2 ≤ Fintype.card G) (d : 3 ≤ Fintype.card D) (I : Finset G) :
    let good : Set {U : Mat G D // Cell I U} := {U | Clean I U.val}
    IsOpen good ∧ Dense good := by
  let X := {U : Mat G D // Cell I U}
  let good : Set X := {U | Clean I U.val}
  change IsOpen good ∧ Dense good
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro a ha
    have p := (clean_iff a.property).mp ha
    have near : ∀ᶠ V in 𝓝 a.val, Realizes V →
        ∀ r s i j, Hit V r s i j → Expected I (rect r s i j) := by
      have all : ∀ r s i j, ∀ᶠ V in 𝓝 a.val, Realizes V →
          Hit V r s i j → Expected I (rect r s i j) := by
        intro r s i j
        by_cases h : Hit a.val r s i j
        · exact Eventually.of_forall (fun _ _ _ => p _ _ _ _ h)
        filter_upwards [persists a.property.1 h] with _ n v e
        exact (n v e).elim
      have b : ∀ᶠ V in 𝓝 a.val, ∀ r s i j, Realizes V →
          Hit V r s i j → Expected I (rect r s i j) :=
        eventually_all.mpr fun r => eventually_all.mpr fun s => eventually_all.mpr fun i =>
          eventually_all.mpr (all r s i)
      filter_upwards [b] with V m u r s i j
      exact m r s i j u
    exact ((continuous_subtype_val.tendsto a).eventually near).mono
      (fun b p => (clean_iff b.property).mpr (p b.property.1))
  · rw [dense_iff_inter_open]
    rintro O o ⟨a,ha⟩
    obtain ⟨T,t,rfl⟩ := isOpen_induced_iff.mp o
    obtain ⟨V,y,v,p,_⟩ := improve k d a.property t ha
    exact ⟨⟨V,v⟩,y,p⟩

end Quartet
end

/-! ## 7. Lemma 3.2, explicit seed rows and existence of every nonempty stratum -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

/-- Extend just the prescribed rows. The other rows are mapped to the
    remaining basis vectors by the finite-dimensional extension theorem. -/
lemma complete (F : G → Bool → IX G D → ℂ)
    (ortho : ∀ g b f a, gram (F g b) (F f a) = if (g,b) = (f,a) then 1 else 0) :
    ∃ U : Mat G D, Uni U ∧ ∀ g b, U (t g b) = F g b := by
  let S : Set (IX G D) := Set.range Sum.inl
  let v : IX G D → EuclideanSpace ℂ (IX G D) :=
    Sum.elim (fun gb => WithLp.toLp 2 (F gb.1 gb.2)) (fun _ => 0)
  have asGram (x y : EuclideanSpace ℂ (IX G D)) :
      inner ℂ x y = gram x.ofLp y.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,gram,mul_comm]
  have orth : Orthonormal ℂ (S.restrict v) := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨i,⟨⟨g,b⟩,rfl⟩⟩ ⟨j,⟨⟨f,a⟩,rfl⟩⟩
    rw [asGram]
    simpa [Set.restrict_apply,v,Subtype.ext_iff] using ortho g b f a
  obtain ⟨basis,h⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (IX G D)) = Fintype.card (IX G D)) orth
  refine ⟨fun i => (basis i).ofLp, ?_,?_⟩
  · intro i j
    rw [← asGram]; exact orthonormal_iff_ite.mp basis.orthonormal i j
  · intro g b
    change (basis (t g b)).ofLp = _
    rw [h (t g b) ⟨(g,b),rfl⟩]
    rfl

def spot {X : Type} [DecidableEq X] (r : X) (a : ℂ) : X → ℂ := fun j => if j = r then a else 0
lemma spot_gram {X : Type} [Fintype X] [DecidableEq X] (x : X) (a : ℂ) (v : X → ℂ) :
    gram (spot x a) v = conj a * v x := by
  unfold gram
  rw [sum_eq_single x]
  · simp [spot]
  · intro i _ n; simp [spot,n]
  · simp
lemma gram_add {X : Type} [Fintype X] (x y v : X → ℂ) :
    gram (x+y) v = gram x v + gram y v := by
  simp [gram,add_mul,sum_add_distrib]

variable (I : Finset G) (E : (G ⊕ {g // g ∉ I}) ↪ D)

def seed (g : G) (b : Bool) : IX G D → ℂ :=
  let u : IX G D := c (E (.inl g))
  if b then
    if h : g ∈ I then
      spot u (12/25) + spot (t g false) (-9/25) + spot (t g true) (4/5)
    else
      spot u (4/15) + spot (c (E (.inr ⟨g,h⟩))) (2/3) +
      spot (t g false) (-1/5) + spot (t g true) (2/3)
  else
    spot u (3/5) + spot (t g false) (4/5)

lemma seed_gram (g : G) (b : Bool) (f : G) (a : Bool) :
    gram (seed I E g b) (seed I E f a) = if (g,b) = (f,a) then 1 else 0 := by
  by_cases eq : g = f
  · subst f
    by_cases ig : g ∈ I <;> cases b <;> cases a <;>
      simp [seed,ig,gram_add,spot_gram,Pi.add_apply,spot,c,t,EmbeddingLike.apply_eq_iff_eq] <;>
      norm_num [map_ofNat]
  · by_cases ig : g ∈ I <;> by_cases jf : f ∈ I <;> cases b <;> cases a <;>
      simp [seed,ig,jf,gram_add,spot_gram,Pi.add_apply,spot,c,t,
            EmbeddingLike.apply_eq_iff_eq,Subtype.ext_iff,eq]

lemma seed_tail (g f : G) (b a : Bool) :
    seed I E g b (t f a) ≠ 0 ↔ g = f ∧ (b = true ∨ a = false) := by
  by_cases eq : g = f
  · subst f; by_cases ig : g ∈ I <;> cases b <;> cases a <;> simp [seed,ig,spot,t,c]
  · by_cases ig : g ∈ I <;> cases b <;> cases a <;> simp [seed,ig,spot,t,c,eq,Ne.symm eq]

lemma seed_delta {U : Mat G D} (h : ∀ g b, U (t g b) = seed I E g b) :
    On I U := by
  intro g
  unfold Delta al be ga
  rw [h,h]
  by_cases ig : g ∈ I <;> simp [seed,ig,spot,t,c] <;> norm_num [map_ofNat]

lemma realize (size : Fintype.card D + 1 = Fintype.card G * 2) (ne : I.Nonempty) :
    ∃ U : Mat G D, Cell I U := by
  obtain ⟨g,m⟩ := ne
  have ht : Fintype.card {x // x ∉ I} < Fintype.card G :=
    Fintype.card_subtype_lt (x:=g) (by simpa using m)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (G ⊕ {x // x ∉ I}) ≤ Fintype.card D by rw [Fintype.card_sum]; omega)
  obtain ⟨U,u,h⟩ := complete (seed I e) (seed_gram I e)
  have f : Frame U := ⟨u,fun g b x a => by rw [h]; exact seed_tail I e g x b a⟩
  obtain ⟨V,v,s⟩ := fill f
  exact ⟨V,v,s.on_iff.mpr (seed_delta I e h)⟩

theorem isolate (size : Fintype.card D + 1 = Fintype.card G * 2)
    (k : 2 ≤ Fintype.card G) (ne : I.Nonempty) :
    ∃ U : Mat G D, Cell I U ∧ Clean I U := by
  obtain ⟨U,h⟩ := realize I size ne
  obtain ⟨V,_,v,p,_⟩ := improve k (by omega) h isOpen_univ trivial
  exact ⟨V,v,p⟩
end Quartet
end

/-! ## 8. All guaranteeing lists, minimum size and exact enumeration -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

open scoped Classical

def Supported (q : Square G D) :=
  ∃ r s i j, q = rect r s i j ∧ r ≠ s ∧ i ≠ j ∧
    Mask r i ∧ Mask r j ∧ Mask s i ∧ Mask s j

def Covers (L : Finset (Square G D)) :=
  (∀ q ∈ L, Supported q) ∧
    ∀ U : Mat G D, Realizes U → ∃ q ∈ L, Hits U q

def successes (U : Mat G D) := univ.filter (Hits U)
def group (g : G) : Finset (Square G D) := univ.image (mark g)
def pick (f : G → D ⊕ D) : Finset (Square G D) := univ.image (fun g => mark g (f g))
def winning (n : ℕ) : Finset (Finset (Square G D)) :=
  univ.filter fun L => Covers L ∧ L.card = n

lemma mark_supported (g : G) (x : D ⊕ D) : Supported (mark g x) := by
  cases x with
  | inl i =>
    refine ⟨t g false,t g true,c i,t g false,rfl,?_⟩
    simp [Mask,t,c]
  | inr i =>
    refine ⟨t g true,c i,t g false,t g true,rfl,?_⟩
    simp [Mask,t,c]

lemma mark_inj {g f : G} {x y : D ⊕ D} (h : mark g x = mark f y) : g = f ∧ x = y := by
  have m (r : IX G D) : r ∈ (mark g x).1 ↔ r ∈ (mark f y).1 := by rw [h]
  have n (i : IX G D) : i ∈ (mark g x).2 ↔ i ∈ (mark f y).2 := by rw [h]
  have eq : g = f := by
    have e := m (t g true)
    cases x <;> cases y <;> simpa [mark,rect,t,c] using e
  subst f
  refine ⟨rfl,?_⟩
  cases x with
  | inl i =>
    have e := n (c i)
    cases y <;> simp [mark,rect,c,t] at e
    simp [e]
  | inr i =>
    have e := m (c i)
    cases y <;> simp [mark,rect,c,t] at e
    simp [e]

lemma group_size (g : G) : (group (D:=D) g).card = Fintype.card D * 2 := by
  unfold group
  rw [card_image_of_injective _ (fun _ _ h => (mark_inj h).2),card_univ,Fintype.card_sum]
  omega

lemma pick_size (f : G → D ⊕ D) : (pick f).card = Fintype.card G := by
  unfold pick
  rw [card_image_of_injective _ (fun _ _ h => (mark_inj h).1),card_univ]

lemma pick_inj : Function.Injective (pick (G:=G) (D:=D)) := by
  intro f v e
  funext g
  have m : mark g (f g) ∈ pick v := e ▸ (show mark g (f g) ∈ pick f from mem_image_of_mem _ (mem_univ g))
  obtain ⟨i,_,a⟩ := mem_image.mp m
  obtain ⟨rfl,b⟩ := mark_inj a
  exact b.symm

@[simp] lemma mem_success {U : Mat G D} {q} : q ∈ successes U ↔ Hits U q := by simp [successes]

variable (size : Fintype.card D + 1 = Fintype.card G * 2) (k : 2 ≤ Fintype.card G)
include size
lemma group_subset {U : Mat G D} (h : Realizes U) :
    ∃ g, group g ⊆ successes U := by
  obtain ⟨g,m⟩ := some_line h.toFrame (by omega)
  refine ⟨g,?_⟩
  intro q e
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  exact mem_success.mpr (forced_hits h ⟨g,i,m,rfl⟩)

lemma pick_wins (f : G → D ⊕ D) : Covers (pick f) := by
  constructor
  · intro q n
    obtain ⟨g,_,rfl⟩ := mem_image.mp n
    exact mark_supported _ _
  · intro U h
    obtain ⟨g,e⟩ := group_subset size h
    refine ⟨mark g (f g),mem_image_of_mem _ (mem_univ g),mem_success.mp (e ?_)⟩
    exact mem_image_of_mem _ (mem_univ (f g))

include k
/-- Exactly one group survives in this realization. -/
lemma alone (g : G) : ∃ U : Mat G D, Realizes U ∧ successes U = group g := by
  obtain ⟨U,h,e⟩ := isolate ({g} : Finset G) size k (singleton_nonempty g)
  refine ⟨U,h.1,?_⟩
  ext q
  rw [mem_success,e]
  simp [Expected,group,eq_comm]

theorem covers_iff (L : Finset (Square G D)) : Covers L ↔
    (∀ q ∈ L, Supported q) ∧ ∃ f : G → D ⊕ D, pick f ⊆ L := by
  constructor
  · intro h
    have a : ∀ g, ∃ i, mark g i ∈ L := by
      intro g
      obtain ⟨U,u,e⟩ := alone size k g
      obtain ⟨q,m,z⟩ := h.2 U u
      have v := mem_success.mpr z
      rw [e] at v
      obtain ⟨i,_,rfl⟩ := mem_image.mp v
      exact ⟨i,m⟩
    choose f hf using a
    refine ⟨h.1,f,?_⟩
    intro q m
    obtain ⟨g,_,rfl⟩ := mem_image.mp m
    exact hf g
  · rintro ⟨v,f,e⟩
    refine ⟨v,?_⟩
    intro U u
    obtain ⟨q,m,p⟩ := (pick_wins size f).2 U u
    exact ⟨q,e m,p⟩

theorem lists_count :
    (winning (D:=D) (G:=G) (Fintype.card G)).card =
      (Fintype.card D * 2) ^ Fintype.card G := by
  have e : winning (D:=D) (G:=G) (Fintype.card G) = univ.image pick := by
    ext L
    simp only [winning,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨h,cnt⟩
      obtain ⟨_,f,sub⟩ := (covers_iff size k L).mp h
      exact ⟨f,eq_of_subset_of_card_le sub (by rw [cnt,pick_size])⟩
    · rintro ⟨f,rfl⟩
      exact ⟨pick_wins size f,pick_size f⟩
  rw [e,card_image_of_injective _ pick_inj,card_univ,Fintype.card_fun,Fintype.card_sum,
      Nat.mul_two]

theorem lists_min :
    IsLeast {n : ℕ | ∃ L : Finset (Square G D), Covers L ∧ L.card = n} (Fintype.card G) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  refine ⟨⟨pick (fun _ => .inl i),pick_wins size _,pick_size _⟩,?_⟩
  rintro n ⟨L,h,rfl⟩
  obtain ⟨_,f,s⟩ := (covers_iff size k L).mp h
  simpa [pick_size] using card_le_card s

theorem hits_min :
    IsLeast {n : ℕ | ∃ U : Mat G D, Realizes U ∧ (successes U).card = n}
      (Fintype.card D * 2) := by
  obtain ⟨g⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card G by omega)
  obtain ⟨U,h,e⟩ := alone size k g
  refine ⟨⟨U,h,by rw [e,group_size]⟩,?_⟩
  rintro n ⟨V,v,rfl⟩
  obtain ⟨f,s⟩ := group_subset size v
  simpa [group_size] using card_le_card s
end Quartet
end

/-! ## 9. A sharp blind random choice -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

open scoped Classical

/-- A probability measure on the actual supported rectangles. -/
structure Blind (p : Square G D → ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ p q
  normalized : ∑ q, p q = 1
  valid : ∀ q, ¬ Supported q → p q = 0

def rate (p : Square G D → ℝ) (U : Mat G D) := ∑ q ∈ successes U, p q
def guarantees (p : Square G D → ℝ) (v : ℝ) :=
  ∀ U, Realizes U → v ≤ rate p U

lemma mass_bound {p : Square G D → ℝ} (h : Blind p) :
    ∑ g : G, ∑ q ∈ group g, p q ≤ 1 := by
  let e : G × (D ⊕ D) → Square G D := fun x => mark x.1 x.2
  have inj : Function.Injective e := by
    rintro ⟨g,a⟩ ⟨f,b⟩ eq
    exact Prod.ext (mark_inj eq).1 (mark_inj eq).2
  calc
    _ = ∑ z ∈ univ.image e, p z := by
      rw [sum_image inj.injOn,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro g _
      unfold group
      rw [sum_image]
      · exact fun _ _ _ _ m => (mark_inj m).2
    _ ≤ ∑ q, p q := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => h.nonneg q)
    _ = 1 := h.normalized

theorem maximin (size : Fintype.card D + 1 = Fintype.card G * 2)
    (k : 2 ≤ Fintype.card G) :
    IsGreatest {v : ℝ | ∃ p : Square G D → ℝ, Blind p ∧ guarantees p v}
      (1 / (Fintype.card G : ℝ)) := by
  have hn : 0 < Fintype.card G := by omega
  haveI : Nonempty G := Fintype.card_pos_iff.mp hn
  have kp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast hn
  let v := 1 / (Fintype.card G : ℝ)
  have sum_v : ∑ _ : G, v = 1 := by
    simp [v, nsmul_eq_mul, ne_of_gt kp]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  let f : G → D ⊕ D := fun _ => .inl i
  let p := fun q => if q ∈ pick f then v else 0
  have np : ∀ q, 0 ≤ p q := by
    intro q; unfold p v; split <;> positivity
  have cov := pick_wins size f
  constructor
  · refine ⟨p,⟨np,?_,?_⟩,?_⟩
    · calc
        _ = ∑ q ∈ pick f, p q :=
          (sum_subset (subset_univ _) (fun q _ n => if_neg n)).symm
        _ = ∑ _q ∈ pick f, v := sum_congr rfl (fun q m => if_pos m)
        _ = 1 := by rw [sum_const,pick_size]; simpa only [sum_const,card_univ] using sum_v
    · intro q h
      exact if_neg (fun m => h (cov.1 q m))
    · intro U u
      obtain ⟨q,m,e⟩ := cov.2 U u
      calc
        _ = p q := (if_pos m).symm
        _ ≤ rate p U := single_le_sum (fun q _ => np q) (mem_success.mpr e)
  · rintro w ⟨p,b,h⟩
    have a := mass_bound b
    rw [← sum_v] at a
    obtain ⟨g,_,le⟩ := exists_le_of_sum_le univ_nonempty a
    obtain ⟨U,u,e⟩ := alone size k g
    have a' := h U u
    unfold rate at a'
    rw [e] at a'
    exact a'.trans le

end Quartet
end

/-! ## 10. Bridge to the unitary group and the all-orders theorem -/
open scoped ComplexConjugate Matrix Topology
open Finset Filter
noncomputable section
namespace Quartet
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {G D : Type} [Fintype G] [Fintype D] [DecidableEq G] [DecidableEq D]

open scoped Classical

/-- The predicate used in the proof is equivalent to exact support on a
    member of Mathlib's unitary group over the actual complex numbers. -/
theorem realizes_iff (U : Mat G D) :
    Realizes U ↔ (Matrix.of U ∈ Matrix.unitaryGroup (IX G D) ℂ ∧
      ∀ r i, U r i ≠ 0 ↔ Mask r i) := by
  rw [Matrix.mem_unitaryGroup_iff]
  constructor
  · intro h
    refine ⟨?_,h.exactMask⟩
    ext i j
    change (Matrix.of U * (Matrix.of U)ᴴ) i j = _
    simpa [Matrix.mul_apply, Matrix.one_apply, gram, mul_comm, eq_comm] using h.uni j i
  · rintro ⟨u,h⟩
    refine ⟨⟨?_,fun g b f a => h (t g b) (t f a)⟩,h⟩
    intro i j
    change Matrix.of U * (Matrix.of U)ᴴ = 1 at u
    simpa [Matrix.mul_apply,Matrix.one_apply,gram,mul_comm,eq_comm] using
      congrArg (fun M => M j i) u

def Adj : IX G D ⊕ IX G D → IX G D ⊕ IX G D → Prop
  | .inl r,.inr i => Mask r i
  | .inr i,.inl r => Mask r i
  | _,_ => False

def Connected (G D : Type) :=
  ∀ a b : IX G D ⊕ IX G D, Relation.ReflTransGen Adj a b

theorem connected (x : D) : Connected G D := by
  let hub : IX G D ⊕ IX G D := .inl (c x)
  have a (i : IX G D) : Mask (c x) i := by simp [Mask]
  have b (i : IX G D) : Mask i (c x) := by cases i <;> simp [Mask]
  have toward (p : IX G D ⊕ IX G D) : Relation.ReflTransGen Adj p hub := by
    rcases p with r | i
    · have first : Relation.ReflTransGen Adj (.inl r) (.inr (c x)) := .single (b r)
      exact first.tail (a (c x))
    · exact .single (a i)
  have away (p : IX G D ⊕ IX G D) : Relation.ReflTransGen Adj hub p := by
    rcases p with r | i
    · have first : Relation.ReflTransGen Adj hub (.inr (c x)) := .single (a (c x))
      exact first.tail (b r)
    · exact .single (a i)
  exact fun p q => (toward p).trans (away q)

/-- In particular the line indices in the proof are exactly the ones
    selected by the three entry probabilities of Proposition 2.2. -/
theorem selection (U : Mat G D) (g : G) (h : Realizes U) :
    dep (A U g) (B U g) ↔
      (1 - ‖al U g‖^2) * (1 - ‖ga U g‖^2) - ‖be U g‖^2 = (0 : ℝ) := by
  rw [h.line]
  simp only [Delta, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  norm_cast

abbrev R (k : ℕ) := Fin k
abbrev C (k : ℕ) := Fin (2*k-1)
abbrev Family (k : ℕ) := Mat (R k) (C k)
abbrev Rect (k : ℕ) := Square (R k) (C k)

/-- Theorem 1.1(ii) in the manuscript, together with feasibility,
    Proposition 3.3, existence of every nonempty stratum and Corollary 3.4.
    No input certificate, chosen unitary, density hypothesis or size cap. -/
theorem general (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (IX (R k) (C k)) = 4*k-1 ∧
    Connected (R k) (C k) ∧
    (∃ U : Family k, Realizes U) ∧
    (∀ I : Finset (R k), I.Nonempty →
      (∃ U : Family k, Cell I U ∧ Clean I U) ∧
      IsOpen {U : {U : Family k // Cell I U} | Clean I U.val} ∧
      Dense {U : {U : Family k // Cell I U} | Clean I U.val}) ∧
    (∀ L : Finset (Rect k), Covers L ↔
      (∀ q ∈ L, Supported q) ∧ ∃ f : R k → C k ⊕ C k, pick f ⊆ L) ∧
    IsLeast {n : ℕ | ∃ L : Finset (Rect k), Covers L ∧ L.card = n} k ∧
    (winning (G:=R k) (D:=C k) k).card = (4*k-2)^k ∧
    IsLeast {n : ℕ | ∃ U : Family k, Realizes U ∧ (successes U).card = n} (4*k-2) ∧
    IsGreatest {v : ℝ | ∃ p : Rect k → ℝ, Blind p ∧ guarantees p v} (1 / (k:ℝ)) := by
  have size : Fintype.card (C k) + 1 = Fintype.card (R k) * 2 := by
    simp only [C,R,Fintype.card_fin]; omega
  have kg : 2 ≤ Fintype.card (R k) := by simpa [R]
  have d : 3 ≤ Fintype.card (C k) := by omega
  have e : Fintype.card (C k) * 2 = 4*k-2 := by simp only [C,Fintype.card_fin]; omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (C k) by omega)
  obtain ⟨g⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (R k) by omega)
  obtain ⟨U,u,_⟩ := alone size kg g
  refine ⟨?_,connected x,⟨U,u⟩,fun I h => ⟨isolate I size kg h, open_dense kg d I⟩,
    covers_iff size kg, ?_,?_,?_,?_⟩
  · simp only [IX,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,R,C,Fintype.card_fin]
    omega
  · simpa only [R,Fintype.card_fin] using lists_min size kg
  · have q := lists_count size kg
    rw [e] at q
    simpa only [R,Fintype.card_fin] using q
  · simpa only [e] using hits_min size kg
  · simpa only [R,Fintype.card_fin] using maximin size kg
end Quartet
end
#print axioms Quartet.general
#print axioms Quartet.realizes_iff
#print axioms Quartet.selection

#check Quartet.general
#print axioms Quartet.some_line
#print axioms Quartet.primary
#print axioms Quartet.secondary
#print axioms Quartet.phase_test
#print axioms Quartet.stuck_forced
#print axioms Quartet.fill
#print axioms Quartet.improve
#print axioms Quartet.open_dense
#print axioms Quartet.realize
#print axioms Quartet.isolate
#print axioms Quartet.covers_iff
#print axioms Quartet.lists_min
#print axioms Quartet.lists_count
#print axioms Quartet.hits_min
#print axioms Quartet.maximin

/-! ## 11. The observation budget in Proposition 2.2 -/
noncomputable section
namespace Quartet
open scoped Classical
variable {k : ℕ}

/-- Skip any one of the k pairs. The data contain three real numbers per
    remaining pair. In particular, the rule cannot see the omitted entries. -/
abbrev Slots (skip : R k) := Fin 3 × {g : R k // g ≠ skip}

def readings (skip : R k) (U : Family k) : Slots skip → ℝ := fun s =>
  (![‖al U s.2.val‖^2, ‖be U s.2.val‖^2, ‖ga U s.2.val‖^2] : Fin 3 → ℝ) s.1

def isZero {skip : R k} (p : Slots skip → ℝ) (g : {g : R k // g ≠ skip}) :=
  (1 - p (0,g)) * (1 - p (2,g)) - p (1,g) = 0

def chooseGroup (skip : R k) (p : Slots skip → ℝ) : R k :=
  if e : ∃ g, isZero p g then (Classical.choose e).val else skip

/-- The same function of the observed probabilities works for every realization.
    The conclusion certifies the entire selected group. This uses exact equality
    of reals and makes no finite-precision assertion. -/
theorem observation_bound (hk : 2 ≤ k) (skip : R k) :
    Fintype.card (Slots skip) = 3 * (k-1) ∧
    ∀ U : Family k, Realizes U →
      group (chooseGroup skip (readings skip U)) ⊆ successes U := by
  constructor
  · rw [Fintype.card_prod, Fintype.card_fin]
    simp [R]
  intro U u
  have test (g : {g : R k // g ≠ skip}) :
      isZero (readings skip U) g ↔ Delta U g.val = 0 := by
    rw [← u.line g.val, selection U g.val u]
    rfl
  have works : Delta U (chooseGroup skip (readings skip U)) = 0 := by
    unfold chooseGroup
    split
    · next e => exact (test _).mp (Classical.choose_spec e)
    · next e =>
        obtain ⟨g, h⟩ := some_line u.toFrame (by simp only [R,C,Fintype.card_fin]; omega)
        by_cases f : g = skip
        · exact f ▸ h
        · exact (e ⟨⟨g,f⟩,(test ⟨g,f⟩).mpr h⟩).elim
  intro q m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  exact mem_success.mpr (forced_hits u ⟨_,i,works,rfl⟩)
end Quartet
end

#check Quartet.observation_bound
#print axioms Quartet.observation_bound
