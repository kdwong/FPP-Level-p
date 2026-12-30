import SharedGK.Modules.Basic
import AlgebraicFPP.FundamentalCentralizer

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open SectionSix CompactFactor
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "θ" => complexificationLieEquiv P.theta

/-- The compact part of the centralizer is contained in the compact
Cartan. Thus it is central in the whole centralizer. -/
theorem compact_fundamental_central {X Y : 𝔤}
    (hx : X ∈ D.fundamentalCentralizer) (hk : X ∈ P.k)
    (hy : Y ∈ D.fundamentalCentralizer) : ⁅X,Y⁆ = 0 := by
  let U : P.k := ⟨X,hk⟩
  have hU : U ∈ D.h := by
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := D.h)]
    apply (D.h.mem_normalizer_iff' U).mpr
    intro V hV
    have e : ⁅V,U⁆ = 0 := Subtype.ext (hx ⟨V,hV⟩)
    rw [e]
    exact D.h.zero_mem
  exact hy ⟨U,hU⟩

theorem fundamental_sum_central {X Y : 𝔤}
    (hx : X ∈ D.fundamentalCentralizer) (hy : Y ∈ D.fundamentalCentralizer) :
    ⁅θ X,Y⁆ = -⁅X,Y⁆ := by
  have hm : θ X ∈ D.fundamentalCentralizer := by
    have h : θ X ∈ D.fundamentalCentralizer.map (θ).toLieHom := ⟨X,hx,rfl⟩
    rwa [D.fundamental_theta] at h
  have hk : θ X + X ∈ P.k := by
    apply (cartan_compact_iff_complexTheta_fixed P _).mpr
    rw [map_add,parabolic_complexTheta_involutive (P := P),add_comm]
  apply eq_neg_of_add_eq_zero_left
  have e := D.compact_fundamental_central (D.fundamentalCentralizer.add_mem hm hx) hk hy
  rwa [add_lie] at e

/-- The centralizer is abelian. Its derived algebra is compact, hence
central, and the adjoint identity forces the norm of every bracket to vanish. -/
theorem fundamental_abelian (hD : D.HasKillingNorm) :
    IsLieAbelian D.fundamentalCentralizer := by
  constructor
  intro X Y
  apply Subtype.ext
  change ⁅X.val,Y.val⁆ = 0
  have hm : θ Y.val ∈ D.fundamentalCentralizer := by
    have h : θ Y.val ∈ D.fundamentalCentralizer.map (θ).toLieHom := ⟨_,Y.property,rfl⟩
    rwa [D.fundamental_theta] at h
  have hk : ⁅X.val,Y.val⁆ ∈ P.k := by
    apply (cartan_compact_iff_complexTheta_fixed P _).mpr
    rw [LieEquiv.map_lie,D.fundamental_sum_central X.property hm,
      lie_skew (θ Y.val) X.val,D.fundamental_sum_central Y.property X.property,
      lie_skew X.val Y.val]
  have hz := D.compact_fundamental_central
    (D.fundamentalCentralizer.lie_mem X.property Y.property) hk (D.fundamental_adjoint hD X)
  have hz' : ⁅P.compactAdjoint X.val,⁅X.val,Y.val⁆⁆ = 0 := by
    rw [← lie_skew,hz,neg_zero]
  have he := P.compactAdjoint_ad X.val Y.val ⁅X.val,Y.val⁆
  rw [hz',map_zero] at he
  exact Classical.byContradiction fun hn ↦ diagonal_ne_zero (P := P) hn he

end ClassicalFPP.CompactWeightData
