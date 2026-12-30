import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureSpinWeights
import AlgebraicFPP.CliffordFullSign

/-! Identification of both dual spin tensors from their two highest weights. -/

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

open SectionSeven.Axes
variable {n c : ℕ}
variable (f : RealFrame (CompactRowIndex (Fin ε) (Fin a))
    (CompactRowIndex (Fin δ) (Fin b)) n c)
local notation "D₀" => signaturePlane P hθ f
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule

local notation "T₀" => signatureToralUnit P hθ D hD
local notation "p₀" => signatureToralPlane f

private local instance (m : ℕ) : Module.Finite ℂ (standardSpace (Fin m)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin m) / 2))).ExteriorAlgebra

local notation "Cl₀" m:max => CliffordAlgebra (form (Fin m)) →ₐ[ℂ]
  End ℂ (standardSpace (Fin m))

private theorem dualSpin_nontrivial (hn : 0 < n) (ht : 0 < c) (F : Cl₀ n) (G : Cl₀ c) :
    Nontrivial (Dual ℂ (spinTensorSpace F G 1 1)) := by
  have hd : 0 < Module.finrank ℂ (Dual ℂ (spinTensorSpace F G 1 1)) := by
    rw [Subspace.dual_finrank_eq]
    change 0 < Module.finrank ℂ ((spinRow F 1) ⊗[ℂ] (spinRow G 1))
    rw [Module.finrank_tensorProduct,
      spinRow_dimension hn F 1 (one_mul _),spinRow_dimension ht G 1 (one_mul _)]
    exact Nat.mul_pos (spinDimension_pos n) (spinDimension_pos c)
  exact Module.finrank_pos_iff.mp hd

def SpinPlanePair (μ σ : CompactType A₀) : Prop :=
  ∃ (F : Cl₀ n) (G : Cl₀ c) (z w : ℂ), z*z = 1 ∧ w*w = 1 ∧
    DualPlaneType (D₀) μ.action ((firstRow c F z).tprod (secondRow n G w)) ∧
    DualPlaneType (D₀) σ.action ((firstRow c F (-z)).tprod (secondRow n G w))

variable [P.pairCoordinates.Presentation]

theorem signature_spin_pair (hn : 0 < n) (ht : 0 < c)
    (hN : D.HasKillingNorm) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    {μ σ : CompactType A₀} {χ ψ : Dual ℂ D.h}
    (hμ : D.IsHighestWeight μ χ) (hσ : D.IsHighestWeight σ ψ)
    (hx : ∀ i, χ ((T₀) i) * χ ((T₀) i) = 1/4)
    (hex : ∀ (F : Cl₀ n) (G : Cl₀ c) (z w : ℂ),
      RealizesSigns F G z w (p₀) (fun i ↦ χ ((T₀) i)) →
      RealizesSigns F G (-z) w (p₀) (fun i ↦ ψ ((T₀) i))) :
    SpinPlanePair P hθ f μ σ := by
  obtain ⟨F,hF⟩ := exists_full_rows n hn
  obtain ⟨G,hG⟩ := exists_full_rows c ht
  obtain ⟨z,w,hz,hw,hs⟩ := signature_signs_exist P hθ D hD f F G
    (dualSpin_nontrivial hn ht F G) χ hx
  have hsz : (-z)*(-z) = 1 := (neg_mul_neg z z).trans hz
  refine ⟨F,G,z,w,hz,hw,?_,?_⟩
  · exact signature_spin_of_highest P hθ f F G z w D (hF z hz) (hG w hw) hN hA hc hμ
      (spin_highest_of_signs P hθ D hD f F G z w hN hε hδ hpos hμ hs)
  exact signature_spin_of_highest P hθ f F G (-z) w D (hF (-z) hsz) (hG w hw) hN hA hc hσ
    (spin_highest_of_signs P hθ D hD f F G (-z) w hN hε hδ hpos hσ (hex F G z w hs))

end ClassicalFPP.SectionSix
