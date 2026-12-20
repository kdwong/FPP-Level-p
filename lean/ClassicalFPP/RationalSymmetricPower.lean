import ClassicalFPP.SymmetricAlgebraCoaction
import ClassicalFPP.SymmetricPowerAlgebra
import ClassicalFPP.SymmetricPowerLinearEquiv
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.RationalComoduleProduct
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-! Rational actions on the literal symmetric tensor powers. -/

noncomputable section
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

local notation "S" => SymmetricAlgebra ℂ V
local notation "ι" => SymmetricAlgebra.ι ℂ V

variable (d : TauCeti.Comodule ℂ B V)

private def symmetricPointAlgebraHom (p : B →ₐ[ℂ] ℂ) : S →ₐ[ℂ] S :=
  ((Algebra.TensorProduct.rid ℂ ℂ S).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ S) p)).comp
      (SymmetricAlgebraCoaction.algebraMap d)

private theorem symmetricPointAlgebraHom_apply (p : B →ₐ[ℂ] ℂ) (a : S) :
    symmetricPointAlgebraHom d p a = atPoint p (SymmetricAlgebraCoaction.comodule d) a := by
  have h : ((Algebra.TensorProduct.rid ℂ ℂ S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ S) p)).toLinearMap =
      LinearMap.tensorComponent p.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    change Algebra.TensorProduct.rid ℂ ℂ S (a ⊗ₜ[ℂ] p b) = p b • a
    rfl
  exact LinearMap.congr_fun h (SymmetricAlgebraCoaction.algebraMap d a)

/-- Every algebraic point acts on a homogeneous symmetric tensor by applying
the defining action to each tensor factor. -/
theorem symmetricPower_inclusion_atPoint (n : ℕ) (p : B →ₐ[ℂ] ℂ)
    (z : Sym[ℂ]^n V) :
    atPoint p (SymmetricAlgebraCoaction.comodule d) (SymmetricPowerAlgebra.inclusion n z) =
      SymmetricPowerAlgebra.inclusion n (symmetricPowerLinearMap (atPoint p d) n z) := by
  letI := d
  letI := SymmetricAlgebraCoaction.comodule d
  have hι (v : V) : atPoint p (SymmetricAlgebraCoaction.comodule d) (ι v) =
      ι (atPoint p d v) :=
    atPoint_natural p ι (SymmetricAlgebraCoaction.generatorHom d).map_coact v
  have h : (symmetricPointAlgebraHom d p).toLinearMap.comp
      (SymmetricPowerAlgebra.inclusion n) =
      (SymmetricPowerAlgebra.inclusion n).comp (symmetricPowerLinearMap (atPoint p d) n) := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro v
    change symmetricPointAlgebraHom d p
      (SymmetricPowerAlgebra.inclusion n (SymmetricPower.tprod ℂ v)) =
      SymmetricPowerAlgebra.inclusion n
        (symmetricPowerLinearMap (atPoint p d) n (SymmetricPower.tprod ℂ v))
    rw [SymmetricPowerAlgebra.inclusion_tprod, symmetricPowerLinearMap_tprod,
      SymmetricPowerAlgebra.inclusion_tprod, map_prod]
    simp only [symmetricPointAlgebraHom_apply, hι, Function.comp_apply]
  exact (symmetricPointAlgebraHom_apply d p _).symm.trans (LinearMap.congr_fun h z)

variable (hB : AlgebraicPointsSeparate B) [FiniteDimensional ℂ V]

private def symmetricPowerRange (n : ℕ) :
    letI := SymmetricAlgebraCoaction.comodule d
    TauCeti.Subcomodule ℂ B S :=
  subcomoduleOfAlgebraicPoints hB (SymmetricAlgebraCoaction.comodule d)
    (LinearMap.range (SymmetricPowerAlgebra.inclusion (V := V) n)) (by
      rintro p _ ⟨z, rfl⟩
      exact ⟨symmetricPowerLinearMap (atPoint p d) n z,
        (symmetricPower_inclusion_atPoint d n p z).symm⟩)

/-- The rational representation on the literal symmetric tensor power,
with its canonical inclusion into the symmetric algebra. -/
@[implicit_reducible] def symmetricPowerComodule (n : ℕ) : TauCeti.Comodule ℂ B (Sym[ℂ]^n V) :=
  letI := SymmetricAlgebraCoaction.comodule d
  let T := symmetricPowerRange d hB n
  transport T.instComodule
    (LinearEquiv.ofInjective (SymmetricPowerAlgebra.inclusion n)
      (SymmetricPowerAlgebra.inclusion_injective n))

/-- The inclusion of a symmetric tensor power is a rational intertwining map. -/
theorem symmetricPowerComodule_inclusion (n : ℕ) :
    (SymmetricPowerAlgebra.inclusion n).rTensor B ∘ₗ (symmetricPowerComodule d hB n).coact =
      (SymmetricAlgebraCoaction.comodule d).coact ∘ₗ SymmetricPowerAlgebra.inclusion n := by
  letI := SymmetricAlgebraCoaction.comodule d
  let T := symmetricPowerRange d hB n
  let e : Sym[ℂ]^n V ≃ₗ[ℂ] T :=
    LinearEquiv.ofInjective (SymmetricPowerAlgebra.inclusion n)
      (SymmetricPowerAlgebra.inclusion_injective n)
  letI := symmetricPowerComodule d hB n
  exact (T.subtype.comp (transportHom T.instComodule e)).map_coact

/-- At every complex algebraic point the rational symmetric power has
the prescribed symmetric-power action. -/
theorem symmetricPowerComodule_atPoint (n : ℕ) (p : B →ₐ[ℂ] ℂ) :
    atPoint p (symmetricPowerComodule d hB n) = symmetricPowerLinearMap (atPoint p d) n := by
  ext z
  apply SymmetricPowerAlgebra.inclusion_injective n
  exact (atPoint_natural p (SymmetricPowerAlgebra.inclusion n)
    (symmetricPowerComodule_inclusion d hB n) z).symm.trans
      (symmetricPower_inclusion_atPoint d n p z)

end ClassicalFPP.RationalComodule
