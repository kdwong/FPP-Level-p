import SharedGK.Modules.Basic
import AlgebraicFPP.VoganOrthogonalSpectrum
import AlgebraicFPP.VoganQuaternionicSpectrum

/-! The external inputs in §§9.1–9.3, in coordinates on the inducing
data. See docs/knowledge/paper/admissions.md and Justification.md.
The comparison in each correspondence concerns the whole Levi. -/

set_option Elab.async false
namespace ClassicalFPP.SectionNine.External
open ABPTV

/-- Dong–Wong, §4, proof of Conjecture 2.7, spherical complex case.
The first complex parameter is half the real exponent. -/
axiom complex_spherical : SphericalAdjointStatement

/-- Vogan, §§5–6 and 7–10, in the real ordinary model. The compact labels
and the two-box rule are those of Okada, §3. This uses the ordinary
compact realization with degree-one limit planes, before restriction.
Proposition 10.2 is applied only to full Hermitian representations. -/
axiom real_correspondence : RealLeviTheorem

/-- Vogan, §§5–6, Lemmas 7.4, 8.8 and 9.1, Corollary 9.4 and
Proposition 10.2 for the quaternionic group with the positive
scalars acting trivially. -/
axiom quaternionic_correspondence : QuaternionicLeviTheorem

end ClassicalFPP.SectionNine.External

namespace ClassicalFPP.ABPTV

/-- The factor comparison and the restriction to the positive component
expressed in the real compact labels of §9.3. -/
theorem real_orthogonal_labels : OrthogonalLabelCharacters :=
  SectionNine.External.real_correspondence.labels SectionNine.External.complex_spherical

/-- The factor comparison on the quaternionic group of §9.2. -/
theorem quaternionic_angular_characters : QuaternionicAngularCharacters :=
  SectionNine.External.quaternionic_correspondence.angular_characters
    SectionNine.External.complex_spherical

#print axioms real_orthogonal_labels
#print axioms quaternionic_angular_characters
end ClassicalFPP.ABPTV
