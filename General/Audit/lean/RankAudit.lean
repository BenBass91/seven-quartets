import Bridge
/- Additional checks on the interpretation of v1.0.0. These proofs use
   Quartets and the public correspondence check. They are not a second
   derivation of the selection theorem. -/
open Quartet
open Submodule
namespace RankAudit
variable {k : ℕ}
abbrev Row (k : ℕ) := (R k ⊕ R k) ⊕ C k
abbrev Col (k : ℕ) := C k ⊕ (R k ⊕ R k)
abbrev Label (k : ℕ) := IX (R k) (C k)

-- Written order: a,b,c on rows, core,p,q on columns. The maps work for all k.
def rows (k : ℕ) : Row k ≃ Label k where
  toFun
    | .inl (.inl g) => t g false
    | .inl (.inr g) => t g true
    | .inr i => c i
  invFun
    | .inl (g,false) => .inl (.inl g)
    | .inl (g,true) => .inl (.inr g)
    | .inr i => .inr i
  left_inv := by rintro ((g|g)|i) <;> rfl
  right_inv := by rintro (⟨g,b⟩|i); · cases b <;> rfl
                  rfl

def cols (k : ℕ) : Col k ≃ Label k :=
  (Equiv.sumComm _ _).trans (rows k)

def paper (r : Row k) (j : Col k) : Prop :=
  match r, j with
  | .inl (.inl g), .inr (.inl f) => g = f
  | .inl (.inl _), .inr (.inr _) => False
  | .inl (.inr g), .inr (.inl f) => g = f
  | .inl (.inr g), .inr (.inr f) => g = f
  | _, _ => True

theorem supportMatch (r : Row k) (j : Col k) :
    Mask (rows k r) (cols k j) ↔ paper r j := by
  rcases r with ((g|g)|i) <;> rcases j with (l|(f|f)) <;>
    simp [rows,cols,t,c,Mask,paper]

-- Evaluate span dimension in the full space of complex functions on core columns.
theorem rank_iff {D : Type} (x y : D → ℂ) (hx : x ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ ({x,y} : Set (D → ℂ))) = 1 ↔ dep x y := by
  constructor
  · intro h
    let S := Submodule.span ℂ ({x,y} : Set (D → ℂ))
    let a : S := ⟨x, subset_span (by simp)⟩
    let b : S := ⟨y, subset_span (by simp)⟩
    have ha : a ≠ 0 := fun e => hx (congrArg Subtype.val e)
    obtain ⟨z,hz⟩ := exists_smul_eq_of_finrank_eq_one h ha b
    exact ⟨z,fun i => (congrFun (congrArg Subtype.val hz) i).symm⟩
  · rintro ⟨z,h⟩
    have m : y ∈ Submodule.span ℂ ({x} : Set (D → ℂ)) :=
      mem_span_singleton.mpr ⟨z,funext fun i => (h i).symm⟩
    rw [Set.pair_comm x y, span_insert_eq_span m]
    exact finrank_span_singleton hx

def rankSpace (I : Finset (R k)) (U : Family k) : Prop :=
  Matrix.of U ∈ Matrix.unitaryGroup (Label k) ℂ ∧
  (∀ r : Row k, ∀ j : Col k, U (rows k r) (cols k j) ≠ 0 ↔ paper r j) ∧
  ∀ g, Module.finrank ℂ (Submodule.span ℂ ({A U g,B U g} : Set (C k → ℂ))) = 1 ↔ g ∈ I

theorem rankSpace_eq (I : Finset (R k)) :
    rankSpace I = (Cell I : Family k → Prop) := by
  funext U
  apply propext
  have maskEq : (∀ r : Row k, ∀ j : Col k, U (rows k r) (cols k j) ≠ 0 ↔ paper r j) ↔
      (∀ r i, U r i ≠ 0 ↔ Mask r i) := by
    simp only [← supportMatch]
    constructor
    · intro p r i
      obtain ⟨a,rfl⟩ := (rows k).surjective r
      obtain ⟨b,rfl⟩ := (cols k).surjective i
      exact p a b
    · exact fun p a b => p _ _
  unfold rankSpace
  rw [maskEq, ← and_assoc, ← realizes_iff]
  apply and_congr_right
  intro h
  apply forall_congr'
  intro g
  have hn : A U g ≠ 0 := by
    obtain ⟨i,hi⟩ := h.has_core (t g false)
    exact fun e => hi (congrFun e i)
  rw [rank_iff _ _ hn,h.line]
  
theorem rank33 (hk : 2 ≤ k) (I : Finset (R k)) (hi : I.Nonempty) :
    (∃ U, rankSpace I U ∧ Audit.exact I U) ∧
    IsOpen {U : {U // rankSpace I U} | Audit.exact I U.val} ∧
    Dense {U : {U // rankSpace I U} | Audit.exact I U.val} := by
  rw [rankSpace_eq, Audit.exact_eq]
  exact (general k hk).2.2.2.1 I hi

-- The entire top-tail block is held fixed. Both topology statements are
-- relative to this smaller set, including at points with extra hits.
def fiber (I : Finset (R k)) (U V : Family k) := rankSpace I V ∧ Same U V

theorem fixedFiber (hk : 2 ≤ k) (I : Finset (R k)) (U : Family k) (u : rankSpace I U) :
    (∃ V, fiber I U V ∧ Audit.exact I V) ∧
    IsOpen {V : {V // fiber I U V} | Audit.exact I V.val} ∧
    Dense {V : {V // fiber I U V} | Audit.exact I V.val} := by
  have near (X : Family k) (x : fiber I U X) (O : Set (Family k)) (o : IsOpen O) (m : X ∈ O) :
      ∃ V ∈ O, fiber I U V ∧ Audit.exact I V := by
    have a := x.1
    rw [rankSpace_eq] at a
    obtain ⟨V,y,v,p,s⟩ := improve (by simpa [R] using hk) (by simp [C]; omega) a o m
    exact ⟨V,y,⟨by rwa [rankSpace_eq],x.2.trans s⟩,by rwa [Audit.exact_eq]⟩
  have x : fiber I U U := ⟨u,fun _ _ _ _ => rfl⟩
  obtain ⟨V,_,v,p⟩ := near U x Set.univ isOpen_univ trivial
  refine ⟨⟨V,v,p⟩,?_,?_⟩
  · have op : IsOpen {W : {W // rankSpace I W} | Audit.exact I W.val} := by
      rw [rankSpace_eq, Audit.exact_eq]
      exact (open_dense (by simpa [R] using hk) (by simp [C]; omega) I).1
    let f : {V // fiber I U V} → {V // rankSpace I V} := fun V => ⟨V.val,V.property.1⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    exact op.preimage hf
  · rw [dense_iff_inter_open]
    rintro O o ⟨W,w⟩
    obtain ⟨S,s,rfl⟩ := isOpen_induced_iff.mp o
    obtain ⟨Y,y,a,b⟩ := near W.val W.property S s w
    exact ⟨⟨Y,a⟩,y,b⟩
#print axioms supportMatch
#print axioms rank_iff
#print axioms rank33
#print axioms fixedFiber
end RankAudit
