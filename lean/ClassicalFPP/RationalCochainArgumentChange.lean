import ClassicalFPP.RationalCochainAction

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]

section AlternatingArguments

variable {L M V : Type u} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [AddCommGroup V] [Module ℂ V]

/-- A rational linear equivalence of Lie-cochain arguments induces a
rational change of arguments on alternating cochains. -/
theorem cochainDomLCongr_colinear (hB : AlgebraicPointsSeparate B)
    (cL : TauCeti.Comodule ℂ B L) (cM : TauCeti.Comodule ℂ B M)
    (cV : TauCeti.Comodule ℂ B V) (e : L ≃ₗ[ℂ] M)
    (he : (e.toLinearMap.rTensor B).comp cL.coact = cM.coact.comp e.toLinearMap) (n : ℕ) :
    let f := AlternatingMap.domLCongr ℂ V (Fin n) ℂ e.symm
    (f.toLinearMap.rTensor B).comp (cochainComodule cM cV hB n).coact =
      (cochainComodule cL cV hB n).coact.comp f.toLinearMap := by
  let f := AlternatingMap.domLCongr ℂ V (Fin n) ℂ e.symm
  apply colinear_of_algebraicPoints hB
  intro p q
  let k := toConv p
  change f (atPoint k.ofConv (cochainComodule cM cV hB n) q) =
    atPoint k.ofConv (cochainComodule cL cV hB n) (f q)
  rw [cochainComodule_atPoint, cochainComodule_atPoint]
  apply AlternatingMap.ext
  intro v
  change atPoint k.ofConv cV (q (fun i ↦ atPoint (k⁻¹).ofConv cM (e (v i)))) =
    atPoint k.ofConv cV (q (fun i ↦ e (atPoint (k⁻¹).ofConv cL (v i))))
  exact congrArg (fun w : Fin n → M ↦ atPoint k.ofConv cV (q w))
    (funext fun i ↦ atPoint_natural (k⁻¹).ofConv e.toLinearMap he (v i))

end AlternatingArguments

end ClassicalFPP.LieCochain
