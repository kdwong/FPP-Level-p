import ClassicalFPP.SectionFiveExchangeReverseFibre
import ClassicalFPP.SectionFiveExchangeOrderedCasimir
import ClassicalFPP.SectionFiveExchangeHighestCasimir

/-! The reverse coefficient after reordering an exchange plane. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct DirectSum BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

private local instance comparisonFibreGroup (ν : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option maxHeartbeats 2800000 in
/-- The reverse map of the additional row has a nonzero trace at the
highest vector. After reordering the two planes its projected trace gives
a nonzero independent-line coefficient, with any prescribed nonzero
scalar normalization. -/
theorem exchangeReturnCoefficient
    {T : Type} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T] [Nontrivial T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    [LieModule.IsIrreducible ℂ exchangeLie T]
    (ν : Weight 2) (hk : ν 0 ≤ 1) (hkl : ν 0 ≤ ν 1)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (π : Equiv.Perm (Fin 2)) (F : T →ₗ[ℂ] Z) (scalar : ℂ) (hScalar : scalar ≠ 0)
    (cBottom : ℂ) (hBottom : cBottom = (exchangeCasimir (ν 1 : ℝ) (ν 0 : ℝ) : ℂ))
    (v : T) (hv : v ≠ 0)
    (hvH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ =
      (((ν 1 + 1 : ℕ) : ℂ) * a + ((1 - ν 0 : ℕ) : ℂ) * b) • v)
    (hvA : ⁅exchangeE 0, v⁆ = 0) (hvB : ⁅exchangeE 1, v⁆ = 0) :
    let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
    let W₂ := ⨂[ℂ] k : Fin 2, Sym[ℂ]^(ν k) (ℂ × ℂ)
    letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
    letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
    letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
    letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
    ∀ (Φ : T →ₗ⁅ℂ,G⁆ W₂) (ψ : W₂ →ₗ⁅ℂ,G⁆ T), (∀ w, Φ (ψ w) = w) →
      ∀ (project : Z →ₗ[ℂ] W₂), (∀ z, Φ z = project (F z)) →
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : Module.Finite ℂ U)
        (_ : LieRingModule exchangeLie U) (_ : LieModule ℂ exchangeLie U)
        (_ : LieModule.IsIrreducible ℂ exchangeLie U) (u : U),
        u ≠ 0 ∧ (∀ x y : ℂ, ⁅exchangeH x y, u⁆ = ((ν 1 : ℂ) * x + (ν 0 : ℂ) * y) • u) ∧
        ⁅exchangeE 0, u⁆ = 0 ∧ ⁅exchangeE 1, u⁆ = 0 ∧
        (letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
         letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
         ∃ Ψ : U →ₗ⁅ℂ,G⁆ W₂, Ψ ≠ 0 ∧
           (let S := (LieModule.toEnd ℂ exchangeLie U).comp (symplecticCoordinateLieEquiv π).symm.toLieHom
            let R := (LieModule.toEnd ℂ exchangeLie T).comp (symplecticCoordinateLieEquiv π).symm.toLieHom
            letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
            letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
            letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U S
            letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U S
            ∃ J : U →ₗ⁅ℂ,exchangeLie⁆ (exchangeNoncompact (Fin 2) ⊗[ℂ] T),
              (∀ z, exchangeCasimirOfAction S z = cBottom • z) ∧
              exchangeTraceCoefficient F (J u) ≠ 0 ∧
              ∀ z, scalar • project (exchangeTraceCoefficient F (J z)) = Ψ z)) := by
  intro G W₂
  letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
  letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction ν)
  intro Φ ψ hψ project hjΦ
  obtain ⟨U, hAdd, hMod, hFin, hRing, hLie, hIrr, «ι», u, hu, huH, huA, huB, hFibre⟩ :=
    exchangeReverseFibre ν hk hkl v hv hvH hvA hvB Φ ψ hψ
  letI := hAdd
  letI := hMod
  letI := hFin
  letI := hRing
  letI := hLie
  letI := hIrr
  letI : Nontrivial U := nontrivial_of_ne u 0 hu
  letI : LieRingModule G U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
  letI : LieModule ℂ G U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
  obtain ⟨Ψ, hΨu, hΨeq⟩ := hFibre
  let D := LieModule.toEnd ℂ exchangeLie U
  let D' := D.comp (symplecticCoordinateLieEquiv π).symm.toLieHom
  have hCasimirU (z : U) : exchangeCasimirOfAction D' z = cBottom • z := by
    unfold D'
    rw [exchangeCasimir_reorder, hBottom]
    exact exchangeCompactCasimir_small_highest ![ν 1, ν 0] hkl hk u hu huH huA huB z
  obtain ⟨J, ε, hε, hJtr⟩ :=
    exchangeReorderTensor π «ι» F project Φ.toLinearMap hjΦ
  have hTrace (z : U) : project (exchangeTraceCoefficient F (J z)) = ε • Ψ z := by
    rw [hJtr, hΨeq]
  have hTraceU : exchangeTraceCoefficient F (J u) ≠ 0 := by
    intro hz
    apply smul_ne_zero hε hΨu
    rw [← hTrace, hz, map_zero]
  let Ψ' : U →ₗ⁅ℂ,G⁆ W₂ := (scalar * ε) • Ψ
  have hΨ' : Ψ' ≠ 0 := by
    intro hz
    apply smul_ne_zero (mul_ne_zero hScalar hε) hΨu
    exact DFunLike.congr_fun hz u
  refine ⟨U, hAdd, hMod, hFin, hRing, hLie, hIrr, u, hu, huH, huA, huB,
    Ψ', hΨ', J, hCasimirU, hTraceU, fun z ↦ ?_⟩
  exact (congrArg (fun w ↦ scalar • w) (hTrace z)).trans (mul_smul scalar ε (Ψ z)).symm

end ClassicalFPP.SectionFive
