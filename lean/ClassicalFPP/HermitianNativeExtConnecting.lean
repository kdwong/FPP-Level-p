import ClassicalFPP.HermitianExtTranspose
import ClassicalFPP.ProjectiveHomologyConnecting
import ClassicalFPP.InjectiveHomologyConnecting

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite WithConv
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] projectiveHomologyIsoExt
  injectiveHomologyIsoExt restrictedHermitianDual_injectiveResolution

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "D" => restrictedHermitianDualFunctor γ hB hP

include l hl h₁ in
/-- The actual rational Hermitian dual carries every coefficient short exact
sequence to its contravariant short exact sequence. -/
theorem restrictedHermitianDual_shortExact (S : ShortComplex (Representations.{u} P))
    (hS : S.ShortExact) : (S.op.map (D)).ShortExact := by
  letI : (D).PreservesHomology :=
    restrictedHermitianDualFunctor_preservesHomology γ hB hP l hl h₁
  letI : PreservesFiniteLimits (D) := Functor.preservesFiniteLimits_of_preservesHomology (D)
  letI : PreservesFiniteColimits (D) := Functor.preservesFiniteColimits_of_preservesHomology (D)
  exact hS.op.map_of_exact (D)

variable [HasExt.{u} (Representations.{u} P)]
  (S : ShortComplex (Representations.{u} P)) (hS : S.ShortExact)
  (T : Representations.{u} P) (R : ProjectiveResolution T)

local notation "hD" => restrictedHermitianDual_shortExact γ hB hP l hl h₁ S hS
local notation "hA" => projectiveHomCochainFunctor_map_shortExact ℤ R.complex R.projective
  (S.op.map (D)) (hD)

/-- The source connecting morphism for Hermitian transposition agrees with
the actual ordinary Ext operation, for arbitrary algebraic pair coefficients. -/
theorem hermitianProjectiveHomologyIsoExt_connecting (n : ℕ)
    (η : (R.complex.linearYonedaObj ℤ ((D).obj (op S.X₁))).homology n) :
    (projectiveHomologyIsoExt (R := ℤ) R ((D).obj (op S.X₃)) (n + 1)).hom
      (ShortComplex.ShortExact.δ (hA) n (n + 1) rfl η) =
        ((n + 1 : ℕ) : ℤ).negOnePow •
          (((projectiveHomologyIsoExt (R := ℤ) R ((D).obj (op S.X₁)) n).hom η).comp
            (hD).extClass rfl) :=
  projectiveHomologyIsoExt_connecting R (S.op.map (D)) (hD) n η

local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ T R
local notation "hI" => injectiveHomCochainFunctor_map_shortExact ℤ (I) S hS

/-- The actual dual injective resolution used in Hermitian Ext transposition
has the prescribed native contravariant connecting operation on every class. -/
theorem hermitianInjectiveHomologyIsoExt_connecting (n : ℕ)
    (η : (injectiveExtCochains (R := ℤ) (I) S.X₁).homology n) :
    (injectiveHomologyIsoExt (R := ℤ) (I) S.X₃ (n + 1)).hom
      (ShortComplex.ShortExact.δ (hI) n (n + 1) rfl η) =
        ((n + 1 : ℕ) : ℤ).negOnePow •
          hS.extClass.comp ((injectiveHomologyIsoExt (R := ℤ) (I) S.X₁ n).hom η) (by omega) :=
  injectiveHomologyIsoExt_connecting (I) S hS n η

end ClassicalFPP.Representations
