import SharedGK.Modules.Basic
import ClassicalFPP.RationalVectorStabilizerHopf
import ClassicalFPP.HopfReducednessCharacteristicZero
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-! Triviality of the kernel of a homomorphism on complex points
implies triviality over every complex algebra. -/
noncomputable section
open CategoryTheory TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 470000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
variable {A C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing C] [HopfAlgebra ℂ C]
  [Algebra.FiniteType ℂ A] (w : C →ₐc[ℂ] A)

def kernelIdeal : HopfIdeal ℂ A :=
  (HopfIdeal.ker (Bialgebra.counitBialgHom ℂ C)).map w

theorem kernelIdeal_iff {R : Type} [CommRing R] [Algebra ℂ R]
    (p : A →ₐ[ℂ] R) : (kernelIdeal w).toIdeal ≤ RingHom.ker p.toRingHom ↔
      p.comp w.toAlgHom = (1 : WithConv (C →ₐ[ℂ] R)).ofConv := by
  rw [kernelIdeal,HopfIdeal.map_toIdeal,HopfIdeal.ker_toIdeal,Ideal.map_le_iff_le_comap]
  change (∀ ⦃x : C⦄, Coalgebra.counit (R := ℂ) x = 0 → p (w x) = 0) ↔ _
  constructor
  · intro h
    apply AlgHom.ext
    intro x
    have ht := h (x := x - algebraMap ℂ C (Coalgebra.counit (R := ℂ) x)) (by
      change (Bialgebra.counitAlgHom ℂ C) (_ - _) = 0
      rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply]
      exact sub_self _)
    change (p.comp w.toAlgHom) (_ - _) = 0 at ht
    rw [map_sub,AlgHom.commutes] at ht
    exact sub_eq_zero.mp ht
  intro h x hx
  change (p.comp w.toAlgHom) x = 0
  rw [h]
  change algebraMap ℂ R (Coalgebra.counit (R := ℂ) x) = 0
  rw [hx,map_zero]

variable (hw : ∀ p : WithConv (A →ₐ[ℂ] ℂ),
    p.ofConv.comp w.toAlgHom = (1 : WithConv (C →ₐ[ℂ] ℂ)).ofConv → p = 1)

include hw in
theorem kernel_augmentation (x : A) :
    x - algebraMap ℂ A (Coalgebra.counit (R := ℂ) x) ∈ (kernelIdeal w).toIdeal := by
  let H := CommHopfAlgCat.of ℂ A
  let I : HopfIdeal ℂ H := kernelIdeal w
  let T := CommHopfAlgCat.quotient H I
  let f : A →ₐc[ℂ] T := (CommHopfAlgCat.mkQuotient H I).hom
  have he : RingHom.ker f.toAlgHom.toRingHom = (kernelIdeal w).toIdeal :=
    CommHopfAlgCat.mkQuotient_ker H I
  letI : Algebra.FiniteType ℂ T :=
    Algebra.FiniteType.of_surjective f.toAlgHom (CommHopfAlgCat.mkQuotient_surjective H I)
  letI : IsReduced T := isReduced_hopf_overComplex
  rw [←he]
  change f (_ - _) = 0
  apply algebraicPointsSeparate_of_reduced_finiteType T
  intro p
  let q := p.comp f.toAlgHom
  have hq : (kernelIdeal w).toIdeal ≤ RingHom.ker q.toRingHom := by
    rw [←he]
    intro a ha
    change f a = 0 at ha
    change p (f a) = 0
    rw [ha,map_zero]
  have h : q = (1 : WithConv (A →ₐ[ℂ] ℂ)).ofConv :=
    congrArg WithConv.ofConv (hw (toConv q) ((kernelIdeal_iff w q).mp hq))
  rw [map_zero]
  change q (_ - _) = 0
  rw [map_sub,AlgHom.commutes,h]
  exact sub_self _

include hw in
theorem kernel_all_algebras {R : Type} [CommRing R] [Algebra ℂ R]
    (p : WithConv (A →ₐ[ℂ] R))
    (h : p.ofConv.comp w.toAlgHom = (1 : WithConv (C →ₐ[ℂ] R)).ofConv) : p = 1 := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  have he := (kernelIdeal_iff w p.ofConv).mpr h (kernel_augmentation w hw x)
  change p.ofConv (_ - _) = 0 at he
  rw [map_sub,AlgHom.commutes] at he
  exact sub_eq_zero.mp he

#print axioms kernel_all_algebras
end ClassicalFPP.ABPTV.InvariantDifferentials
