import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureToralPlanes
import AlgebraicFPP.SpinToralEigenvectors
import AlgebraicFPP.SpinCorootBound
import AlgebraicFPP.SignatureSpinEquivalence
import ClassicalFPP.SectionSevenPairCoroot

/-! A prescribed sign pattern is sufficient for the identification of
a genuine highest type on the two spin rows. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)


local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
open SectionSeven.Axes
variable {n c : ℕ}
local notation "Row₁" => CompactRowIndex (Fin ε) (Fin a)
local notation "Row₂" => CompactRowIndex (Fin δ) (Fin b)
local notation "U₀" => orthogonalCompactBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "V₀" => orthogonalCompactBasisInverse (Fin ε) (Fin a) (Fin δ) (Fin b)
variable (f : RealFrame (CompactRowIndex (Fin ε) (Fin a))
    (CompactRowIndex (Fin δ) (Fin b)) n c)
local notation "D₀" => signaturePlane P hθ f
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W)
  (z w : ℂ)

local notation "T₀" => signatureToralUnit P hθ D hD
local notation "p₀" => signatureToralPlane f
local notation "π₀" => signatureSpinAction P hθ f F G z w
local notation "π₁" => oppositeDual (π₀)

theorem spinToralUnit_action (i : Ix) :
    (π₁) ((T₀) i).val = dualCartanPlane F G z w ((p₀) i) := by
  change -((π₀) ((T₀) i).val).dualMap = _
  rw [signatureToralUnit_plane P hθ f D hD,map_smul,signatureSpinAction_plane]
  rfl

include P hθ D hD in
theorem dualCartan_commute (i j : Ix) :
    Commute (dualCartanPlane F G z w ((p₀) i)) (dualCartanPlane F G z w ((p₀) j)) := by
  haveI : IsLieAbelian D.h := by
    rw [hD]
    exact signatureStandardCompactCartan_isLieAbelian _ _ _ _ P
  have h : ⁅((T₀) i).val,((T₀) j).val⁆ = (0 : P.k) :=
    congrArg Subtype.val (trivial_lie_zero _ _ ((T₀) i) ((T₀) j))
  have he := congrArg (π₁) h
  rw [(π₁).map_lie,map_zero,spinToralUnit_action,spinToralUnit_action,Ring.lie_def] at he
  exact sub_eq_zero.mp he

theorem signature_signs_exist
    (hn : Nontrivial (Dual ℂ (spinTensorSpace F G 1 1)))
    (χ : Dual ℂ D.h) (hx : ∀ i, χ ((T₀) i) * χ ((T₀) i) = 1/4) :
    ∃ z w : ℂ, z*z = 1 ∧ w*w = 1 ∧ RealizesSigns F G z w (p₀) (fun i ↦ χ ((T₀) i)) :=
  realize_signs F G (p₀) (fun _ _ h ↦ signatureToralPlane_separate f h)
    (dualCartan_commute P hθ D hD f F G) hn _ hx

theorem signatureToralUnit_decomposition (Y : D.h) :
    Y = ∑ i : Ix, (basis₀) i Y • (T₀) i := by
  apply equal_of_dual_basis (basis₀)
  intro j
  simp only [map_sum,map_smul,smul_eq_mul,signatureToralUnit_eval,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem spin_highest_of_signs
    (hN : D.HasKillingNorm) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    {μ : CompactType A₀} {χ : Dual ℂ D.h} (hμ : D.IsHighestWeight μ χ)
    (hs : RealizesSigns F G z w (p₀) (fun i ↦ χ ((T₀) i))) :
    SpinDualHighest P hθ f F G z w D χ := by
  obtain ⟨l,hl,he⟩ := hs
  have ht (i : Ix) : (π₁) ((T₀) i).val l = χ ((T₀) i) • l := by
    rw [spinToralUnit_action]
    exact he i
  have h (Y : D.h) : (π₁) Y.val l = χ Y • l := by
    let J := (π₁).comp D.h.incl
    have hu (i : Ix) : J ((T₀) i) l = χ ((T₀) i) • l := ht i
    change J Y l = χ Y • l
    rw [signatureToralUnit_decomposition P hθ D hD Y]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hu,smul_smul,
      Finset.sum_smul,smul_eq_mul]
  refine ⟨l,hl,h,highest_of_plane_squares (ε := ε) (δ := δ) hN
    (basis₀) (T₀) (signatureToralUnit_eval P hθ D hD) ?_ hμ (π₁) ?_ h⟩
  · intro γ hγ
    rw [hpos] at hγ
    exact signature_positive_coroot P hθ D hD hε hδ γ hγ
  intro i v
  rw [spinToralUnit_action]
  exact dualCartanPlane_square F G z w ((p₀) i) v

end ClassicalFPP.SectionSix
