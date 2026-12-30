import AlgebraicFPP.PairedCovectorReal
import AlgebraicFPP.PairedCovectorBracket
import AlgebraicFPP.RegularSplitData
import AlgebraicFPP.RegularSplitWeight
import AlgebraicFPP.SpinDualTensor
import AlgebraicFPP.SpinOrdinarySelection
import AlgebraicFPP.SpinOrdinaryDiagonal
import AlgebraicFPP.SpinTensorTranspose

/-! The ordinary line for a split grading in the two spin rows. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (H : ℂ ⊗[ℝ] g₀) [(splitLevi P H).Presentation]
  (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hreal : complexificationConjugation g₀ H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A} 
  (J₀ : ((Fin (c+d) → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)

local notation "ξ₀" => pairedCovector J₀ (firstAxes c d) I
local notation "hξ" => pairedCovector_compact J₀ (firstAxes c d) I
local notation "N" => splitInduction P H K hP hreal hp
local notation "κ" => K.complexPoints

private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra

variable {X : HC.{0} ρP.pair} {x : Fin c → ℝ} {ε δ : ℕ}

/-- For the given real tensor coordinates on the noncompact summand,
translation is the sum of the indicated diagonal entries. The compact
stabilizer, inducing parameter and sign character are obtained from
the ordinary series at the initial point. -/
theorem OrdinaryLineData.of_split
    (Z : Representations.{0} (splitLevi P H))
    (ν : Dual ℂ (splitQuotient (splitLevi P H)))
    (hJ : ∀ u, complexificationConjugation g₀ (J₀ (pairedBasis (c+d) c u)).val =
      (J₀ (pairedBasis (c+d) c u)).val)
    (hZ : finrank ℂ Z.V = 1) (D : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (hD : D.positiveElement.val = H)
    (hχ : ∃ C₀ : PositiveCartan (ℂ ⊗[ℝ] g₀),
      C₀.HasRealInfinitesimalCharacter (ABPTV.inCoordinates ρP X).action)
    (hX : Simple X)
    (hsub : Representations.IsSubquotient (ABPTV.inCoordinates ρP X)
      (ordinaryRay N Z (splitLine N (regularSplitData P H K hP hreal hp D hD) ν
          (splitFunctional P H ξ₀ hξ)) origin))
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c₀ : RationalRepresentation A V) (σ : CompactType A)
    {F : CliffordAlgebra (form (Fin (c+d))) →ₐ[ℂ] Module.End ℂ (standardSpace (Fin (c+d)))}
    {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] Module.End ℂ (standardSpace (Fin c))}
    {ε₀ δ₀ : ℂ} (hε₀ : ε₀ * ε₀ = 1) (hδ₀ : δ₀ * δ₀ = 1) (Ω : SpinPairMap (c+d) c K.K)
    (r : Representation.Equiv ((typeAt κ μ).dual.comp Ω.p) ((Ω.first F ε₀).tprod (Ω.second G δ₀)))
    (u : Representation.Equiv ((Representation.dual ((pointRepresentation c₀).comp κ)).comp Ω.p)
      (Ω.small))
    (w : Representation.Equiv ((typeAt κ σ).dual.comp Ω.p)
      ((Ω.first F (-ε₀)).tprod (Ω.second G δ₀)))
    (j : IntertwiningMap (Ω.large.tprod Ω.small)
      ((adjointAt κ P.pairCoordinates).comp Ω.p))
    (y : Fin c → ℂ) (hH : H = j (pairedElement (firstAxes c d) y))
    (hj : ∀ v, j v = (J₀ v).val)
    (hC : SpinLineCriterion N Z K (regularSplitData P H K hP hreal hp D hD) ν
      (splitFunctional P H ξ₀ hξ) hP ξ₀ d I μ (fun τ ↦ τ.Occurs (compactTensor c₀ σ)))
    (hd : d ≤ 1) (hI : I.Nonempty)
    (hstd : SpinRayExchanges (P := P) K x I ε δ d X μ (fun τ ↦ τ.Occurs (compactTensor c₀ σ))
      (ordinaryRay N Z (splitLine N (regularSplitData P H K hP hreal hp D hD) ν
        (splitFunctional P H ξ₀ hξ)))) :
    OrdinaryLineData (P := P) X μ ε δ d x I (fun τ ↦ τ.Occurs (compactTensor c₀ σ)) := by
  let ζ := ξ₀
  have hk : ∀ x : P.k, ζ x.val = 0 := hξ
  have hr := pairedCovector_real J₀ (firstAxes c d) I hJ
  have hb (Y : ℂ ⊗[ℝ] g₀) : ζ ⁅H,Y⁆ = 0 := by
    rw [hH]
    exact pairedCovector_bracket J₀ (firstAxes c d) I κ Ω K.separating j hj y Y
  have hz (a : Fin (c+d)) (i : Fin c) :
      ζ (j (Pi.basisFun ℂ (Fin (c+d)) a ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i)) =
        if i ∈ I ∧ firstAxes c d i = a then 1 else 0 := by
    have h := pairedCovector_matrix J₀ (firstAxes c d) I a i
    rw [pairedBasis,Basis.tensorProduct_apply] at h
    rw [hj]
    exact h
  let S := regularSplitData P H K hP hreal hp D hD
  let ξ := splitFunctional P H ζ hk
  have hζ := splitFunctional_projection P H K hP hreal hp D hD ζ hk hb
  obtain ⟨W⟩ := InducingWeight.of_regular_split H K hP hreal hp Z S ν ξ hr hk hζ hZ
    D hD ((ABPTV.inCoordinates_simple ρP X).mp hX) hχ hsub
  refine OrdinaryLineData.of_initial N Z K S ν ξ hP
    (split_induction_sum P H K hP hreal hp)
    (split_induction_tangent P H K hP hreal hp)
    (split_projection_onto P H K hP hreal hp)
    ζ hr hk hζ hC hZ W hX hsub ho ?_ hd hI hstd
  exact OrdinarySpinFrame.of_diagonal H K hP hreal hp (compactTensor c₀ σ) hε₀ hδ₀ Ω
    (pairedTranspose (Ω := Ω) (σ := adjointAt κ P.pairCoordinates) j) r
    (compactTensorDualRows κ Ω.p c₀ σ.action u w) j y hH
    (pairedTranspose_diagonal (Ω := Ω) (σ := adjointAt κ P.pairCoordinates) j (firstAxes c d) I ζ hz)

end ClassicalFPP.SectionSeven
