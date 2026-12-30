import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationNormalizedForms

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- A normalized change of order as in Lemma 3.11. The local parameter
can be restricted to a path approaching the wall. The operators are
specified on the regular set and their normalization on the lowest copy
is independent of the parameter. -/
structure NormalizedOrderChange (μ : CompactType A₀)
    (S S' : ClassicalFPP.Representations.{0} P) (J J' : HC.{0} R.pair)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ) where
  H' : (inCoordinates (P := P) R J').InvariantHermitianForm γ
  separating : H'.toForm.SeparatingLeft
  j : IntertwiningMap (krep μ.action) (krep S.coaction)
  j' : IntertwiningMap (krep μ.action) (krep S'.coaction)
  hj : j ≠ 0
  hj' : j' ≠ 0
  i : IntertwiningMap (krep μ.action) (krep (inCoordinates R J).coaction)
  i' : IntertwiningMap (krep μ.action) (krep (inCoordinates R J').coaction)
  hi : i ≠ 0
  hi' : i' ≠ 0
  agree : ∀ u v, H.toForm (i u) (i v) = H'.toForm (i' u) (i' v)
  T : Type
  [topology : TopologicalSpace T]
  regular : Set T
  t₀ : T
  limit : t₀ ∈ closure regular
  r : T → ℝ
  r' : T → ℝ
  hr : ContinuousAt r t₀
  hr' : ContinuousAt r' t₀
  α : T → g →ₗ⁅ℂ⁆ Module.End ℂ S.V
  α' : T → g →ₗ⁅ℂ⁆ Module.End ℂ S'.V
  hα : α t₀ = S.action
  hα' : α' t₀ = S'.action
  a : g → Module.End ℂ S.V
  b : g → Module.End ℂ S.V
  a' : g → Module.End ℂ S'.V
  b' : g → Module.End ℂ S'.V
  ha : ∀ t X, α t X = a X + (r t : ℂ) • b X
  ha' : ∀ t X, α' t X = a' X + (r' t : ℂ) • b' X
  f : ∀ t, t ∈ regular → IntertwiningMap (krep S.coaction) (krep S'.coaction)
  hf : ∀ t ht X x, f t ht (α t X x) = α' t X (f t ht x)
  hU : ∀ t ht u, f t ht (j u) = j' u

end ClassicalFPP.SectionThree
