import SharedGK.Modules.Basic
import AlgebraicFPP.MatrixFactorSymmetry
import AlgebraicFPP.Symplectic.SingleBlockFrame

/-! Reflection symmetry of a matrix factor on a single content level.
The two rows are indexed in an arbitrary order. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction.MatrixFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {S : Type} [LieRing S] [LieAlgebra ℂ S] {n : ℕ}
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (a : Fin n → D.h)
  (ha : ∀ i, LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact (a i)) =
    e (single i i 1,0))

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => (LieHom.fst ℂ (M) S).comp e.symm.toLieHom
local notation "g₂" => (LieHom.snd ℂ (M) S).comp e.symm.toLieHom
local notation "k" => (j).toLinearMap.comp C.includeCompact

variable [IsLieAbelian Q.C.h]

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  [Nonempty (Fin n)]


variable {p q : ℕ} (ι : Fin n ≃ Fin p ⊕ Fin q)
local notation "s" => SectionFive.Rows.side ∘ ι

include ha in
theorem single_level
    (hs : ∀ Y : Q.l, Y.val ∈ P.k → ∀ i l, (f) Y i l ≠ 0 → (s) i = (s) l)
    (hk : ∀ i l, i ≠ l → (s) i = (s) l → (e (single i l 1,0)).val ∈ P.k)
    (X : Representations.{0} Q.leviPair) (τ : LeviCompactType B) (ζ : Dual ℂ D.h)
    (ho : τ.Occurs X.coaction) (hζ : C.IsLeviHighestWeight τ ζ)
    (lam : Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X lam)
    (u : UnitaryWeight p q) (hu : u.IsDominantIntegral) (hw : ∀ i, ζ (a i) = u.rowEntry (ι i))
    (m : ℝ) (hc : ∀ d : UnitaryBlockDatum p q, d.IsValid → u = d.lowestWeight →
      ∀ i₀, (d.block i₀).content = m) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, lam (C.includeCompact (a (σ i))) =
      2 * (m : ℂ) - lam (C.includeCompact (a i)) := by
  obtain ⟨d,hd,he⟩ := hu.blocks
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  let l := Sum.elim d.topBlock d.bottomBlock (ι i)
  obtain ⟨hconst,R,b,hb,hp⟩ := UnitaryBlockDatum.single_block_frame ι hd
    (hc d hd he.symm) l
  refine symmetric C e a ha (s) hs hk X τ ζ ho hζ lam hχ ?_ m R b hb ?_
  · intro i l hi
    rw [hw,hw,← he]
    exact hconst i l hi
  intro i
  rw [hw,hw,← he]
  exact hp i

end ClassicalFPP.PolarRestriction.MatrixFactor
