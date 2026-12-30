import SharedGK.Modules.Basic
import AlgebraicFPP.CartanRootTransport
import AlgebraicFPP.ChamberConjugacy

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {g h : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [LieRing h] [LieAlgebra ℂ h] [FiniteDimensional ℂ h] [IsKilling ℂ h]

namespace CartanTransport
variable {D : LieSubalgebra ℂ g} {J : LieSubalgebra ℂ h} (t : CartanTransport D J)

theorem subalgebra_map : D.map t.F.toLieHom = J := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (t.eq ⟨x,hx⟩) ▸ (t.e ⟨x,hx⟩).property
  · intro hy
    obtain ⟨x,eq⟩ := t.e.surjective ⟨y,hy⟩
    exact ⟨x.val,x.property,(t.eq x).symm.trans (congrArg Subtype.val eq)⟩

variable [D.IsCartanSubalgebra] [J.IsCartanSubalgebra]

theorem roots_eval (α : D.root) (H : D) : (t.roots α).val (t.e H) = α.val H :=
  congrArg α.val (t.e.symm_apply_apply H)

end CartanTransport

namespace PositiveCartan
variable (C : PositiveCartan g) (f : g ≃ₗ⁅ℂ⁆ h)

/-- The chosen positive element is carried along with its Cartan subalgebra. -/
def imageBy : PositiveCartan h := by
  let J := C.h.map f.toLieHom
  letI : J.IsCartanSubalgebra := Langlands.RootData.isCartanSubalgebra_map_of_lieEquiv C.h f
  let t : CartanTransport C.h J := ⟨f, f.ofSubalgebras C.h J rfl,fun _ ↦ rfl⟩
  refine ⟨J,t.e C.positiveElement,?_⟩
  intro β
  obtain ⟨α,rfl⟩ := t.roots.surjective β
  rw [t.roots_eval]
  exact C.regular α

def imageTransport : CartanTransport C.h (C.imageBy f).h :=
  ⟨f, f.ofSubalgebras C.h _ rfl,fun _ ↦ rfl⟩

theorem image_positive :
    (C.imageTransport f).Positive C.positiveElement (C.imageBy f).positiveElement := by
  intro α
  let t := C.imageTransport f
  change 0 < (α.val C.positiveElement).re ↔ 0 < ((t.roots α).val (t.e C.positiveElement)).re
  rw [t.roots_eval]

end PositiveCartan
end ClassicalFPP
