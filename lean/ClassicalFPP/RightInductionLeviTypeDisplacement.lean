import ClassicalFPP.RightInductionWeightDisplacement
import ClassicalFPP.LeviCompactTypeExistence
import ClassicalFPP.RationalSemisimple

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open TauCeti.Comodule TauCeti.Subcomodule
open scoped TensorProduct MonoidAlgebra

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "K" => P.compactLiePair hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

/-- A compact Levi highest vector in a rational module gives an occurring
simple rational Levi type of the same highest weight. -/
theorem exists_occurring_leviType_of_highest
    (Z : Representations.{u} Q.leviPair) (ν : C.Weight)
    (hν : C.HasLeviHighestWeight Z.coaction ν) :
    ∃ σ : LeviCompactType B, σ.Occurs Z.coaction ∧ C.IsLeviHighestWeight σ ν := by
  classical
  let _ := Z.coaction
  obtain ⟨z, hz, hzCartan, hzPositive⟩ := hν
  let ρ := pointRepresentation Z.coaction
  let R := ℂ[WithConv (B →ₐ[ℂ] ℂ)]
  letI : IsSemisimpleModule R ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (pointRepresentation_semisimple C.leviPoints C.levi_isLinearlyReductive Z.coaction)
  obtain ⟨s, e, _, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R ρ.asModule
  obtain ⟨m, hm⟩ : ∃ m : s, e (ρ.asModuleEquiv.symm z) m ≠ 0 := by
    by_contra! h
    have he : e (ρ.asModuleEquiv.symm z) = 0 := DFinsupp.ext h
    have hz' : ρ.asModuleEquiv.symm z = 0 := e.injective (he.trans e.map_zero.symm)
    exact hz (ρ.asModuleEquiv.symm.injective (hz'.trans ρ.asModuleEquiv.symm.map_zero.symm))
  let d := (pointSubrepresentationOrderIso C.leviPoints Z.coaction).trans
    Subrepresentation.subrepresentationSubmoduleOrderIso
  let S := d.symm m.val
  let _ := S.instComodule
  letI : IsSimpleModule R m.val := hs m
  have hS : IsAtom S := (d.symm.isAtom_iff m.val).mpr (isSimpleModule_iff_isAtom.mp inferInstance)
  letI : Module.Finite ℂ S := finite_of_isAtom hS
  let p₀ : ρ.asModule →ₗ[R] m.val := (DFinsupp.lapply m).comp e.toLinearMap
  let p : Z.V →ₗ[ℂ] S :=
    (p₀.restrictScalars ℂ).comp ρ.asModuleEquiv.symm.toLinearMap
  let ρS := pointRepresentation S.instComodule
  have hp (k : WithConv (B →ₐ[ℂ] ℂ)) (x : Z.V) : p (ρ k x) = ρS k (p x) := by
    apply Subtype.ext
    let a := MonoidAlgebra.single k (1 : ℂ)
    have hs (v : ρ.asModule) : ρ.asModuleEquiv (a • v) = ρ k (ρ.asModuleEquiv v) := by
      rw [Representation.asModuleEquiv_map_smul]
      exact DFunLike.congr_fun (ρ.asAlgebraHom_single_one k) _
    have hx : ρ.asModuleEquiv.symm (ρ k x) = a • ρ.asModuleEquiv.symm x := by
      apply ρ.asModuleEquiv.injective
      rw [hs, ρ.asModuleEquiv.apply_symm_apply, ρ.asModuleEquiv.apply_symm_apply]
    have h₁ : (p (ρ k x) : Z.V) = ρ k (p x : Z.V) := by
      change ρ.asModuleEquiv (p₀ (ρ.asModuleEquiv.symm (ρ k x))).val =
        ρ k (ρ.asModuleEquiv (p₀ (ρ.asModuleEquiv.symm x)).val)
      rw [hx, p₀.map_smul, Submodule.coe_smul, hs]
    have h₂ := atPoint_natural k.ofConv S.subtype.toLinearMap S.subtype.map_coact (p x)
    change ρ k (p x : Z.V) = (ρS k (p x) : Z.V) at h₂
    exact h₁.trans h₂
  let f : Hom ℂ B Z.V S :=
    (pointHomEquiv C.leviPoints Z.coaction S.instComodule).symm
      ⟨p, fun k ↦ LinearMap.ext (hp k)⟩
  have hF : f z ≠ 0 := hm
  have hνS : C.HasLeviHighestWeight S.instComodule ν := by
    refine ⟨f z, hF, fun H ↦ ?_, fun y hy ↦ ?_⟩
    · exact (differential_natural (C.tangent H) f z).trans
        ((congrArg f (hzCartan H)).trans (map_smul f (ν H) z))
    · exact (differential_natural y f z).trans
        ((congrArg f (hzPositive y hy)).trans (map_zero f))
  have hsimple : Nontrivial S ∧ ∀ T : TauCeti.Subcomodule ℂ B S, T = ⊥ ∨ T = ⊤ := by
    refine ⟨nontrivial_of_ne _ _ hF, fun T ↦ ?_⟩
    have hTS : T.map S.subtype ≤ S := map_le_iff.mpr fun x _ ↦ x.property
    rcases hS.le_iff.mp hTS with hbot | htop
    · left
      apply TauCeti.Subcomodule.ext
      intro x
      constructor
      · intro hx
        have he := mem_map_of_mem S.subtype hx
        rw [hbot, mem_bot] at he
        exact mem_bot.mpr (Subtype.ext he)
      · intro hx
        exact (mem_bot.mp hx) ▸ T.carrier.zero_mem
    · right
      apply TauCeti.Subcomodule.ext
      intro x
      refine ⟨fun _ ↦ mem_top _, fun _ ↦ ?_⟩
      have hx : (x : Z.V) ∈ T.map S.subtype := htop.symm ▸ x.property
      obtain ⟨y, hy, he⟩ := mem_map.mp hx
      exact (Subtype.ext he : y = x) ▸ hy
  obtain ⟨σ, hσ, eσ, heσ⟩ := C.exists_leviCompactType_of_simple_highest
    S.instComodule hsimple ν hνS
  letI := σ.action
  let F : Hom ℂ B (Fin σ.dim → ℂ) S := ⟨eσ.toLinearMap, heσ⟩
  refine ⟨σ, ⟨S.subtype.comp F, ?_⟩, hσ⟩
  intro h
  have he := LinearMap.congr_fun h (eσ.symm (f z))
  change (eσ (eσ.symm (f z)) : Z.V) = 0 at he
  rw [eσ.apply_symm_apply] at he
  exact hF (Subtype.ext he)

/-- An occurring compact highest weight in actual right induction
determines an occurring compact Levi type, with the determinant shift
and the displayed root displacement. -/
theorem exists_rightInduction_leviType_displacement
    (Z : Representations.{u} Q.leviPair) (n : ℕ)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = η A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    ∃ (σ : LeviCompactType B) (ν : C.Weight) (b : C.RightInductionRootDisplacement),
      σ.Occurs Z.coaction ∧ C.IsLeviHighestWeight σ ν ∧
      η = ν + C.noncompactShift + (RightInductionRootDisplacement.weight C b) := by
  obtain ⟨b, z, hz, hcartZ, hposZ⟩ :=
    C.exists_rightInduction_highestWeight_displacement Z n T hT η v hv hcart hpos f hf
  let ν := η - C.noncompactShift - (RightInductionRootDisplacement.weight C b)
  obtain ⟨σ, hσocc, hσ⟩ :=
    C.exists_occurring_leviType_of_highest Z ν ⟨z, hz, hcartZ, hposZ⟩
  refine ⟨σ, ν, b, hσocc, hσ, ?_⟩
  dsimp only [ν]
  abel

end ClassicalFPP.BottomLayerCartan
