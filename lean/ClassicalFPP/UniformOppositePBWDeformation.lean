import ClassicalFPP.OppositeInducedGrading

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- All opposite induced modules in a deformation have one common PBW
coordinate space, with the same ordered nilradical basis and the same
filtration degrees. -/
theorem exists_uniformOppositePBWCoordinates
    (σ : ℝ → Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ (I : Type g) (o : LinearOrder I) (b : Module.Basis I ℂ Q.u)
      (E : ∀ t : ℝ,
        compactLieInducedModule Q.oppositeParabolic
          ((σ t).comp Q.oppositeLeviProjection) ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V)),
      letI : LinearOrder I := o
      (∀ (t : ℝ) (α : I →₀ ℕ) (v : V),
        E t ((pbwMonomial ℂ (ℂ ⊗[ℝ] g₀) (fun i ↦ (b i : ℂ ⊗[ℝ] g₀))
          (α.toMultiset.sort (· ≤ ·))) •
            compactLieInducedGenerator Q.oppositeParabolic
              ((σ t).comp Q.oppositeLeviProjection) v) = Finsupp.single α v) ∧
      (∀ (t : ℝ) (n : ℕ)
          (w : compactLieInducedModule Q.oppositeParabolic
            ((σ t).comp Q.oppositeLeviProjection)),
        w ∈ compactLieInducedFiltration Q.oppositeParabolic
          ((σ t).comp Q.oppositeLeviProjection) n ↔
          ∀ α ∈ (E t w).support, Finsupp.degree α ≤ n) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℂ Q.u
  let b : Module.Basis I ℂ Q.u := Module.Free.chooseBasis ℂ Q.u
  let J := Module.Free.ChooseBasisIndex ℂ Q.oppositeParabolic
  let c : Module.Basis J ℂ Q.oppositeParabolic :=
    Module.Free.chooseBasis ℂ Q.oppositeParabolic
  let o : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder I := o
  letI : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  have h (t : ℝ) := exists_compactLieInduced_PBW_equiv
    Q.oppositeParabolic ((σ t).comp Q.oppositeLeviProjection)
    Q.u.toSubmodule Q.isCompl_radical_oppositeParabolic b c
  choose E hgen hfil using h
  exact ⟨I, o, b, E, hgen, hfil⟩

end ClassicalFPP.ProperThetaStableParabolic
