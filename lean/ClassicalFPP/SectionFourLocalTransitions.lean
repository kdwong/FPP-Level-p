import ClassicalFPP.SplitSymplecticEndTransition
import ClassicalFPP.SplitSymplecticEndCompactSmoothMultiplicity
import ClassicalFPP.SplitSymplecticEndActualCompact
import ClassicalFPP.SplitSymplecticEndCompactIntersection
import ClassicalFPP.SplitSymplecticEndOriginalCompact
import ClassicalFPP.SplitSymplecticEndNativeLine
import ClassicalFPP.SplitSymplecticEndRealParabolicGroup
import ClassicalFPP.SplitSymplecticEndRealLinePerp
import ClassicalFPP.SplitSymplecticEndRealLeviQuotient
import ClassicalFPP.SplitSymplecticEndRealLeviForm
import ClassicalFPP.SplitSymplecticEndRealLeviCoordinates
import ClassicalFPP.SplitSymplecticEndRealLeviSection
import ClassicalFPP.SplitSymplecticEndRealLeviInducing
import ClassicalFPP.SplitSymplecticEndRealLeviInducingSection
import ClassicalFPP.SplitSymplecticEndRealRankZeroComparison
import ClassicalFPP.SectionFourPlaneVk
import ClassicalFPP.SectionFourPlaneVkTransition
import ClassicalFPP.SplitSymplecticEndCompactLineCharacter
import ClassicalFPP.SplitSymplecticEndLineParameterCharacter
import ClassicalFPP.SplitSymplecticEndLineSignCharacter
import ClassicalFPP.SplitSymplecticEndGeneralParameterShift
import ClassicalFPP.SplitSymplecticEndRankZeroCompact
import ClassicalFPP.SplitSymplecticEndFullLieGroup
import ClassicalFPP.SplitSymplecticEndLowestTypeMultiplicity
import ClassicalFPP.SplitSymplecticEndRankOneSL2
import ClassicalFPP.SplitSymplecticEndRankOneIndex
import ClassicalFPP.SplitSymplecticEndRankOneParabolicSL2
import ClassicalFPP.SplitSymplecticEndRankOneCompactSL2
import ClassicalFPP.SplitSymplecticEndRankOneRotationCompact
import ClassicalFPP.SplitSymplecticEndRankOneFactorization
import ClassicalFPP.SplitSymplecticEndRankOneModulus
import ClassicalFPP.SplitSymplecticEndRankOneRotationFactorization
import ClassicalFPP.SplitSymplecticEndRankOneLieGroup
import ClassicalFPP.SplitSymplecticEndRankOnePrincipalSeries
import ClassicalFPP.SplitSymplecticEndRankOneParabolicAtlas
import ClassicalFPP.SplitSymplecticEndRankOneRootLie
import ClassicalFPP.SplitSymplecticEndRankOneCompactRotationSmooth
import ClassicalFPP.SplitSymplecticEndRankOneParabolicCurves
import ClassicalFPP.SplitSymplecticEndRankOneParabolicTangent
import ClassicalFPP.SplitSymplecticEndRankOneParabolicRootDifferential
import ClassicalFPP.SplitSymplecticEndRankOneActionSpecialization
import ClassicalFPP.SplitSymplecticEndRankOneRaisingVector
import ClassicalFPP.SplitSymplecticEndRankOneSmoothIwasawaRadius
import ClassicalFPP.SplitSymplecticEndRankOneSmoothIwasawaFactorization
import ClassicalFPP.SplitSymplecticEndRankOneCompactRealization
import ClassicalFPP.SplitSymplecticEndRankOneCompactIntersection
import ClassicalFPP.SplitSymplecticEndRankOneUnconditionalTransition
import ClassicalFPP.SplitSymplecticEndRankOneCompactEndpoint
import ClassicalFPP.SplitSymplecticEndRankOneCompactIntegralScalar
import ClassicalFPP.SplitSymplecticEndRankOneParabolicBasis
import ClassicalFPP.SplitSymplecticEndRankOneTangentSum
import ClassicalFPP.SplitSymplecticEndRankOneLieIntegral
import ClassicalFPP.SplitSymplecticEndRankOneWeightTwoOperator
import ClassicalFPP.SectionFourPlaneOriginalTransition
import ClassicalFPP.SectionFourPlaneOriginalOpposite
import ClassicalFPP.SectionFourPlaneNormalizedTransition
import ClassicalFPP.SectionFourPlaneCompactPlaneSection
import ClassicalFPP.SectionFourPlaneConstructedTransition
import ClassicalFPP.SectionFourPlaneLowestCircleTransition
import ClassicalFPP.SectionFourPlaneRealSignCharacter
import ClassicalFPP.SectionFourPlaneSignedNormalization
import ClassicalFPP.SectionFourPlaneSignedFibre
import ClassicalFPP.SectionFourPlaneSignedCompactInduction
import ClassicalFPP.SectionFourPlaneSignedCircle
import ClassicalFPP.SectionFourPlaneSignedJointAction
import ClassicalFPP.SectionFourPlaneSignedSmooth
import ClassicalFPP.SectionFourPlaneSignedAdmissibility
import ClassicalFPP.SectionFourPlaneSignedProperties
import ClassicalFPP.SectionFourPlaneSignedHarishChandra
import ClassicalFPP.SectionFourPlaneSignedLowestTransition
import ClassicalFPP.SectionFourPlaneCompactLieTypes
import ClassicalFPP.SectionFourPlaneCompactSymmetricPowers
import ClassicalFPP.SectionFourPlaneCompactCircleSymmetric
import ClassicalFPP.SectionFourPlaneCompactHighestConstituent
import ClassicalFPP.SectionFourPlaneCompactHighestDimension
import ClassicalFPP.SectionFourPlaneCompactHighestTransport
import ClassicalFPP.SectionFourPlaneCanonicalCompactType
import ClassicalFPP.SectionFourPlaneCanonicalTransition
import ClassicalFPP.SectionFourPlaneCompactHighestUniqueness

/-! Local transitions in Lemmas 4.8 and 4.9.

`SplitSymplecticEnd.symplectic_end_transition` proves the coefficient
`x + A`, where `A = card I`, for the original ambient symplectic Lie
action on the canonical target inclusion. Its derived-Levi term vanishes
identically, including when the complementary symplectic rank is zero.
The original real symplectic matrix group admits a compatible Lie group
structure in every rank, transported from the real points of the smooth
symplectic group scheme.
The real-line parabolic preserves the symplectic perpendicular of its
distinguished isotropic line. Its action on the defining coordinate functional
is inverse to its action on that line.
The parabolic consequently acts on the complementary quotient of that
perpendicular by the distinguished line; this quotient action respects products.
In rank one, preservation of the symplectic form is equivalent to determinant
one; the original real matrix group is topologically isomorphic to the
original `SL₂(ℝ)` matrix group.
This identification is also established for the original `Fin 1` index
of the symplectic-end parabolic.
Under that identification, the original rank-one line parabolic consists
exactly of the upper triangular special linear matrices.
The original rank-one compact subgroup corresponds to the orthogonal
matrices within the special linear group.
Its intersection with the real-line parabolic consists exactly of the
identity and the half-turn through angle `π`; both elements commute with
the rank-one rotation subgroup.
Every standard special-linear rotation is orthogonal, and its inverse image
belongs to the original rank-one compact subgroup. Consequently every
element of the original rank-one symplectic group is a product of an element
of its real-line parabolic and an element of its compact subgroup.
The compact factor can be chosen from the explicit continuous one-parameter
rotation subgroup.
Conjugation by a rank-one parabolic element whose active-line scalar is `a`
acts on the upper-unipotent coordinate by multiplication by `a²`.
The parameter-one split character is exactly `|a|`, the positive square root
of the absolute value of this one-dimensional conjugation determinant.
The rank-one special-linear identification transports a smooth Lie group
structure to the original symplectic group. Its matrix entries, standard
rotation curve, and compact-subgroup inclusion are smooth. With this
structure, the normalized rank-one principal series and its differentiated
right-translation action are defined on the original group; the inducing
character has exponent `x + 1`. Its positive restricted root is twice the
active-line logarithm, and the inducing representation agrees with the
standard normalized positive-root definition. Its compact restriction is
realized as smooth compact induction from the trivial representation of the
actual parabolic--compact intersection.
The constant compact function gives a spherical vector in the actual
rank-one principal series. At split parameter zero, raising this vector
produces a compact weight-two function normalized to equal one at the
identity. Transport through the parameter-independent compact induction
gives a weight-two vector for every complex split parameter. Consequently
the original rank-one raising operator sends the spherical vector to
`(x + 1) / 2` times the weight-two vector as an identity in the full
normalized principal series.
The original rank-one parabolic has an explicit smooth atlas in its two
upper-row entries `(a,b)` with `a ≠ 0`. Its group operations, inclusion in
the original symplectic Lie group, and logarithmic active-line character
are smooth.
The diagonal and upper-unipotent tangents form a basis of its Lie algebra.
The smooth parabolic--compact factorization shows that the differentials of
these subgroups span the Lie algebra of the original symplectic group.

The original real compact symplectic group is identified, as a topological
group, with the unitary group by realification. The finite-dimensional unitary
group has a Lie group structure for which its defining matrix inclusion is
smooth. The proposed compact intersection is exactly the stabilizer of the
active real isotropic line inside the realified unitary group. It acts on
that line by its prescribed sign. This product is embedded injectively in
the original real symplectic compact group after coordinate reindexing, and
its image is exactly the stabilizer of the active real coordinate line.
Thus it is the intersection of the original real line parabolic with the
original real compact subgroup.
The parabolic action on its distinguished real line defines a nonzero
multiplicative character; on this compact intersection it is precisely
the active sign character.
Its logarithmic absolute value defines a homomorphism to the additive real
group, and its exponential against any complex parameter `x` is the
unnormalized split character `|χ_line|^x`. The latter character is trivial
on the compact intersection.
The sign character of the real line scalar is constructed on the entire
parabolic. Its `m`-th power times the split character has value
`sgn(χ_line)^m |χ_line|^x`; on the compact intersection it restricts to
the `m`-th power of the active sign coordinate.

The two prescribed unitary compact representations, `det^A` tensored with
the dual defining and defining representations, respectively, occur in
unitary compact coinduction. Their compact multiplicities are one when the
determinant eigenspace of the complementary inducing representation is the
specified one-dimensional line. The occurrences and multiplicities also
hold in the smooth locally finite part for the constructed unitary Lie group
structure, without an additional smoothness hypothesis. The determinant
eigenline hypothesis follows from the intrinsic assertion that the
determinant-weight subspace has dimension one. Establishing this assertion
for the paper's `H_m` remains.
When the complementary rank is zero, the determinant eigenspace is proved
to be the whole one-dimensional trivial representation, and both compact
multiplicities are one. The prescribed source and target representations of
the resulting `U(1)` are, respectively, its trivial and square characters.

`SectionFour.RealPlane.real_plane_exchange` constructs a nonzero target
compact map for the original special orthogonal representation and proves
that a normalized intertwiner acts there by
`(x - t - (k+1)/2) / (x - t + (k+1)/2)`. The compact Lie action is the
actual differentiated group action, and the target subrepresentation is
constructed from its highest vector. Replacing `t` by `-t` gives `x+t`.

The hypotheses concerning ambient actions are their parabolic evaluation
identities, compact covariance, and their restrictions to the prescribed
source compact type. No transition coefficient or target Casimir scalar
is supplied as a hypothesis.

The real-plane parabolic and compact inclusions are identified with the
differentials of the original real matrix group inclusions. Inflation
through the actual plane Levi projection and the actual normalized
determinant character is proved to equal the matrix-parabolic inducing
action. Its scalar differential on traceless symmetric directions is
`(x - t + 3/2) Y₂₂`.
The restrictions to the source compact type and compact covariance in
matrix coordinates follow from differentiation of the original compact
intertwiner and the actual group adjoint action, respectively.
The opposite parabolic evaluation is obtained by the actual inverse-transpose
group involution, with the plane action twisted by negative transpose and
the parameters changed to `(-x,-t)`. This transport retains the original
compact differential and compact covariance.

`real_plane_exchange_normalized_induction_uniform` constructs both normalized
ambient actions on the same actual compact induced space. Their parabolic
evaluation, compact differentiation, and covariance are proved from actual
induction. A single nonzero target map is chosen before both parameters and
works for every normalized intertwiner. The source compact intertwiner,
its nonzero highest-vector evaluation, and the two primitive inducing
generators are hypotheses of that intermediate theorem.

`real_plane_exchange_constructed_intertwiners` further constructs the source
map by the actual O(2) fibre intertwiner and Frobenius reciprocity. Its identity
evaluation is the prescribed primitive inducing vector. Both source and
target maps are chosen before all parameters. Its inducing hypotheses are
the actual Harish-Chandra condition and two extremal primitive generators;
its source hypothesis is the actual irreducible compact highest-weight type.

`real_plane_exchange_lowest_circle` proves both compact multiplicities to be
one and deduces the primitive inducing generators from irreducibility and
the original lowest integral circle weight. It constructs both compact maps
before the parameters and proves the same uniform transition for the actual
normalized induced actions. The full plane action has trivial infinitesimal
centre before the determinant twist.
The sign of the line determinant in the actual real plane parabolic is a
smooth complex character. On the determinant-one compact intersection it is the
determinant sign of the orthogonal plane Levi factor. Compatibility of this
sign twist with the original normalized inducing Lie action is established:
the sign is locally constant at the identity, and the signed and unsigned
inducing Lie actions agree. The signed compact inducing fibre is the
determinant twist of the original orthogonal-plane representation. Identification
of the resulting compact induced representation with the paper's prescribed
normalized induction remains to be proved. The original orthogonal-plane
Harish-Chandra condition implies that the signed fibre also satisfies it.
Consequently this compact induction carries a normalized ambient Lie
action with the signed parabolic evaluation and the actual compact differential.
The determinant twist is trivial on the plane rotations and has value `-1`
on the original coordinate reflection.
The group--Lie joint action algebra, and therefore its irreducibility,
are unchanged under this scalar character twist.
Smooth local finiteness is preserved by every smooth scalar character twist.
Finite compact multiplicities are preserved when the inverse character is smooth.
For the determinant-sign powers, both properties are established on the
actual orthogonal plane.
The intrinsic lowest-circle transition, including both compact
multiplicities and its uniform rational coefficient, holds for every
determinant-sign parity of the orthogonal-plane fibre.
For each nonnegative integer, an actual smooth irreducible special-orthogonal
compact constituent and a nonzero vector satisfying both primitive equations
for its restricted group differential occur together. This constituent has
dimension `2k+1`, and the vector has circle weight `k`.
For every abstract orthogonal-plane Harish--Chandra module satisfying the
lowest-circle hypothesis, this constructed compact constituent gives both
compact multiplicities and the signed uniform transition coefficient.
Any smooth irreducible special-orthogonal compact type with a primitive
vector of the same highest weight is isomorphic to the constructed type as
an actual compact-group representation.
In particular, the dimension `2k+1` alone determines that type among smooth
irreducible representations of the original special orthogonal group.

Identification with the paper's prescribed `D_k` and higher-rank `H_m`
representations, the remaining sign and opposite-parameter specializations
for the prescribed plane representations, and the higher-rank canonical
normalized symplectic inducing action and source still require proof.
The rank-one raising identity has not yet been compared with the paper's
normalized intertwiner. The full original numbered lemmas are not asserted
complete in this module.
For every positive real split parameter, the normalized sine integral on
the original rank-one principal series defines a compact-group intertwiner,
fixes the spherical vector, and acts by `(1-s)/(1+s)` on the entire
normalized weight-two vector. This normalized integral also intertwines
the full complexified Lie algebra action. Its identification with the paper's
normalized operator and meromorphic continuation remain to be established.
At every complex parameter `x` with `x + 1 ≠ 0`, any Lie-algebra intertwiner
that fixes normalized spherical vectors acts on normalized weight-two vectors
by `(1-x)/(1+x)`.
-/
