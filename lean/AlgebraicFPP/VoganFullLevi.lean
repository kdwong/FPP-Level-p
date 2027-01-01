import SharedGK.Modules.Basic
import AlgebraicFPP.VoganLeviComparison
import AlgebraicFPP.VoganAdjointCoordinates
import AlgebraicFPP.HermitianAngularRows

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

namespace SectionNine
open Descent RationalComodule SectionTen WithConv CompactMultiplicity
open SectionFour SectionFive ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Γ : PairConjugation P}
open Representation.IntertwiningMap (toLinearMapl)


/-- The full Levi module of Vogan, Theorem 6.19 and Proposition 10.2(a),
with an invariant form normalized on its lowest character. The same
module and form will be used for every nonempty angular block. -/
structure FullLevi where
  ring : Type
  [comm : CommRing ring]
  [hopf : HopfAlgebra ℝ ring]
  [ft : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] ring)]
  alg : Type
  [lie : LieRing alg]
  [scalar : LieAlgebra ℂ alg]
  [fin : FiniteDimensional ℂ alg]
  pair : GKCoordinates (ℂ ⊗[ℝ] ring) alg
  data : pair.Presentation
  realForm : PairConjugation pair
  realPoints : CompactRealization ring
  compatible : realForm.coordinate = CoordinateConjugation.complexification ring
  rep : HC.{0} data.pair
  simple : Simple rep
  form : (inCoordinates (P := pair) data rep).InvariantHermitianForm realForm
  nondegenerate : form.toForm.Nondegenerate
  line : CompactType ring
  dim : line.dim = 1
  positive : ∃ v ∈ line.isotypic (inCoordinates data rep).coaction, 0 < (form.toForm v v).re

attribute [instance] FullLevi.comm FullLevi.hopf FullLevi.ft
  FullLevi.lie FullLevi.scalar FullLevi.fin FullLevi.data

/-- The two forms in Proposition 10.2(b) are forms on the respective
multiplicity spaces. The comparison involves the entire Levi module. -/
def FullLevi.compares (Y : FullLevi) (X : HC.{0} R.pair)
    (B : (inCoordinates (P := P) R X).InvariantHermitianForm Γ)
    (θ : CompactType A) {d : ℕ} (ω : RationalRepresentation Y.ring (Fin d → ℂ)) : Prop :=
  ∃ b m,
    IsMultiplicityForm (toLinearMapl (Y.data.action ω) Y.rep.obj.compactAction) Y.form.toForm b ∧
    IsMultiplicityForm (toLinearMapl (R.action θ.action) X.obj.compactAction) B.toForm m ∧
    (inertia b ⊤).2 ≤ (inertia m ⊤).2

/-- The relatively small types in Definition 7.6. A single spherical
factor varies. The character removed from it is restored via the projection
to this factor. All the other factors carry their lowest character.
The compact type of the Levi is written in the coordinates of the varying
compact type. -/
inductive FullLevi.OneFactor (Y : FullLevi) (J : HC.{0} R.pair)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (τ : CompactType A)
    (C : RationalRepresentation Y.ring (Fin τ.dim → ℂ) → Prop) : Prop where
  | tensor {W : Type} [AddCommGroup W] [Module ℂ W]
      (p : Y.data.K →* R.K) (surj : Function.Surjective p)
      (χ : R.K →* ℂ) (ψ : Y.data.K →* ℂ) (γ : Representation ℂ Y.data.K W)
      (D : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (w : W)
      (hw : ∀ k, γ k w = ψ k • w) (hp : 0 < (D w w).re)
      (T : J.obj.V →ₗ[ℂ] W →ₗ[ℂ] Y.rep.obj.V)
      (iso : Function.Bijective (TensorProduct.lift T))
      (ht : ∀ k x y, Y.rep.obj.compactAction k (T x y) =
        χ (p k) • T (J.obj.compactAction (p k) x) (γ k y))
      (a : ℝ) (ha : 0 < a)
      (prod : ∀ x y, (Y.form.toForm (T x y) (T x y)).re =
        a * (D y y).re * (H.toForm x x).re)
      (ω : RationalRepresentation Y.ring (Fin τ.dim → ℂ))
      (twist : ∀ k u, Y.data.action ω k u = (χ (p k) * ψ k) • R.action τ.action (p k) u)
      (corr : C ω)

end SectionNine
end ClassicalFPP
