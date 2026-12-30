import ClassicalFPP.SectionFiveCompactDifferential
import ClassicalFPP.SectionFiveMinusculeOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteTensorProductDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction

/-! Symplectic tensor constituents for actual smooth connected-group representations. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.SectionFive

private local instance (M : Type*) [AddCommGroup M] [Module ℂ M] : Module ℝ M :=
  Module.restrictScalars ℝ ℂ M
private local instance (M : Type*) [AddCommGroup M] [Module ℂ M] : IsScalarTower ℝ ℂ M :=
  IsScalarTower.restrictScalars ℝ ℂ M

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem complexified_tensor_differential_tmul
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W) (hT : Module.Finite ℂ (V ⊗[ℂ] W))
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hT (ρ.tprod τ))
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) (v : V) (w : W) :
    complexifiedFiniteRepresentationDifferential hT (ρ.tprod τ) hσ X (v ⊗ₜ[ℂ] w) =
      (complexifiedFiniteRepresentationDifferential hV ρ hρ X v ⊗ₜ[ℂ] w) +
        (v ⊗ₜ[ℂ] complexifiedFiniteRepresentationDifferential hW τ hτ X w) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    simp only [complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply]
    rw [finiteRepresentationDifferential_tprod_tmul ρ τ hV hW hT hρ hτ hσ X v w]
    simp only [smul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} [FiniteDimensional ℝ E] [I.Boundaryless]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "𝔈" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)

private local instance : LieRingModule 𝔤 𝔈 := LieRingModule.compLieHom 𝔈 minusculeDefiningLieHom
private local instance : LieModule ℂ 𝔤 𝔈 := LieModule.compLieHom 𝔈 minusculeDefiningLieHom

theorem exists_minuscule_group_tensor_constituent
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (η : Representation ℂ K 𝔈) (hη : IsSmoothFiniteRepresentation (I := I) inferInstance η)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ 𝔤)
    (hηd : ∀ (X : 𝔤) (w : 𝔈),
      complexifiedFiniteRepresentationLieHom inferInstance η hη (e.symm X) w =
        minusculeDefiningLieHom X w) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    letI : LieRingModule 𝔤 V := LieRingModule.compLieHom V d
    letI : LieModule ℂ 𝔤 V := LieModule.compLieHom V d
    ∀ (μ : Weight (n + 1)), Antitone μ → ∀ v : V,
      IsHighestWeightVector 𝔥 P (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v →
      ∀ σ : Fin (n + 1) ⊕ Fin (n + 1),
      Antitone (minusculeShift μ σ) ∧ (∀ j, 0 ≤ minusculeShift μ σ j) →
      ∃ t : V ⊗[ℂ] 𝔈, IsHighestWeightVector 𝔥 P
        (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
        ∃ S : Subrepresentation (ρ.tprod η), Representation.IsIrreducible S.toRepresentation ∧
          t ∈ S.toSubmodule := by
  intro d
  letI : Module.Finite ℂ V := hV
  letI : LieRingModule 𝔤 V := LieRingModule.compLieHom V d
  letI : LieModule ℂ 𝔤 V := LieModule.compLieHom V d
  haveI : LieModule.IsIrreducible ℂ 𝔤 V :=
    (finiteDifferential_isIrreducible_iff hV ρ hρ e).mpr inferInstance
  intro μ hμ v hv σ hshift
  obtain ⟨t, ht⟩ := exists_minuscule_tensor_highest μ hμ v hv σ hshift
  obtain ⟨hT, hs⟩ := isSmoothFiniteRepresentation_tprod ρ η hV inferInstance hρ hη
  let D := (complexifiedFiniteRepresentationLieHom hT (ρ.tprod η) hs).comp e.symm.toLieHom
  have hact (X : 𝔤) (z : V ⊗[ℂ] 𝔈) : D X z = ⁅X, z⁆ := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, lie_add, ha, hb]
    | tmul a b =>
      change complexifiedFiniteRepresentationDifferential hT (ρ.tprod η) hs (e.symm X)
        (a ⊗ₜ[ℂ] b) = _
      rw [complexified_tensor_differential_tmul ρ η hV inferInstance hT hρ hη hs,
        TensorProduct.LieModule.lie_tmul_right]
      change _ = complexifiedFiniteRepresentationDifferential hV ρ hρ (e.symm X) a ⊗ₜ[ℂ] b +
        a ⊗ₜ[ℂ] minusculeDefiningLieHom X b
      exact congrArg (fun w : 𝔈 ↦
        complexifiedFiniteRepresentationDifferential hV ρ hρ (e.symm X) a ⊗ₜ[ℂ] b +
          a ⊗ₜ[ℂ] w) (hηd X b)
  have htH (Y : 𝔥) : D (Y : 𝔤) t =
      (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) Y • t :=
    (hact Y t).trans ((LieModule.mem_weightSpace _ _).mp ht.2.1 Y)
  have htP (X : 𝔤) (hX : X ∈ P) : D X t = 0 := (hact X t).trans (ht.2.2 X hX)
  letI : LieRingModule 𝔤 (V ⊗[ℂ] 𝔈) := LieRingModule.compLieHom _ D
  letI : LieModule ℂ 𝔤 (V ⊗[ℂ] 𝔈) := LieModule.compLieHom _ D
  letI : Module.Finite ℂ (V ⊗[ℂ] 𝔈) := hT
  have ht' : IsHighestWeightVector 𝔥 P
      (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t := by
    exact ⟨ht.1, (LieModule.mem_weightSpace _ _).mpr htH, htP⟩
  have hN := isIrreducible_lieSpan_symplectic_highest _ t ht'
  have hS := exists_group_subrepresentation_of_differentiated_irreducible hT (ρ.tprod η) hs e
    (LieSubmodule.lieSpan ℂ 𝔤 {t}) hN
  obtain ⟨S, hS, hcarrier⟩ := hS
  refine ⟨t, ht, S, hS, ?_⟩
  rw [hcarrier]
  exact LieSubmodule.subset_lieSpan rfl

/-- A dominant lowering at content greater than one occurs in the tensor
product with the defining representation of a connected Lie group.
The content condition supplies the terminal nonnegativity inequality. -/
theorem exists_lowering_group_tensor_constituent_above_one
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (η : Representation ℂ K 𝔈) (hη : IsSmoothFiniteRepresentation (I := I) inferInstance η)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ 𝔤)
    (hηd : ∀ (X : 𝔤) (w : 𝔈),
      complexifiedFiniteRepresentationLieHom inferInstance η hη (e.symm X) w =
        minusculeDefiningLieHom X w)
    :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    letI : LieRingModule 𝔤 V := LieRingModule.compLieHom V d
    letI : LieModule ℂ 𝔤 V := LieModule.compLieHom V d
    ∀ {q : ℕ} (α : Weight (n + 1)) (β : Weight q)
      (hα : Antitone α) (hβ : Antitone β) (v : V)
      (hv : IsHighestWeightVector 𝔥 P (minusculeRowWeight (fun j ↦ (α j : ℂ))) v)
      (i : Fin (n + 1))
      (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
      (hc : 1 < content (sites α β) (site α i)),
    ∃ t : V ⊗[ℂ] 𝔈, IsHighestWeightVector 𝔥 P
      (minusculeRowWeight (fun j ↦ (α j : ℂ)) + minusculeSignedWeight (Sum.inr i)) t ∧
      ∃ S : Subrepresentation (ρ.tprod η), Representation.IsIrreducible S.toRepresentation ∧
        t ∈ S.toSubmodule := by
  intro d q α β hα hβ v hv i hshift hc
  have he : minusculeShift α (Sum.inr i) =
      fun j ↦ (α j : ℤ) - if j = i then 1 else 0 := by
    funext j
    by_cases hj : j = i <;> simp [minusculeShift, hj, sub_eq_add_neg]
  apply exists_minuscule_group_tensor_constituent hV ρ hρ η hη e hηd α hα v hv (Sum.inr i)
  rw [he]
  exact ⟨hshift, lowering_nonnegative_above_one hα hβ i hshift hc⟩

end ClassicalFPP.SectionFive
