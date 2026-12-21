module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library and per Solution of `palomar/`, so that the
-- proofs are visible (the module system hides them from a plain `import`). Generate the lines with
--   { find MatrixConcentration -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- No Challenge is imported: each holds a copy of definitions of the library.
import all MatrixBernstein.Solution
import all MatrixConcentration.Bernstein.Bounds
import all MatrixConcentration.Bernstein.Cgf
import all MatrixConcentration.Bernstein.Hermitian
import all MatrixConcentration.Bernstein.OfReal
import all MatrixConcentration.Defs
import all MatrixConcentration.FeigeOfek.Defs
import all MatrixConcentration.FeigeOfek.Discrepancy
import all MatrixConcentration.FeigeOfek.Heavy
import all MatrixConcentration.FeigeOfek.Light
import all MatrixConcentration.FeigeOfek.SixCases
import all MatrixConcentration.FeigeOfek.Theorem
import all MatrixConcentration.ForMathlib.FeigeOfekBernoulli
import all MatrixConcentration.ForMathlib.FeigeOfekGridNet
import all MatrixConcentration.ForMathlib.LaplaceExpRemainder
import all MatrixConcentration.ForMathlib.LaplaceIndependence
import all MatrixConcentration.ForMathlib.LaplaceMatrixIntegral
import all MatrixConcentration.ForMathlib.LaplaceTraceFunction
import all MatrixConcentration.ForMathlib.LiebFunctionalCalculus
import all MatrixConcentration.ForMathlib.LiebPartialMaximization
import all MatrixConcentration.ForMathlib.LiebSemidefiniteOrder
import all MatrixConcentration.ForMathlib.LiebUnitaryCompletion
import all MatrixConcentration.Laplace.Cgf
import all MatrixConcentration.Laplace.Eigenvalues
import all MatrixConcentration.Laplace.LambdaMax
import all MatrixConcentration.Laplace.Master
import all MatrixConcentration.Laplace.Subadditivity
import all MatrixConcentration.Laplace.TraceExp
import all MatrixConcentration.Lieb.Inverse
import all MatrixConcentration.Lieb.Kronecker
import all MatrixConcentration.Lieb.Logarithm
import all MatrixConcentration.Lieb.LogIntegral
import all MatrixConcentration.Lieb.OperatorConvex
import all MatrixConcentration.Lieb.OperatorJensen
import all MatrixConcentration.Lieb.Perspective
import all MatrixConcentration.Lieb.RelativeEntropy
import all MatrixConcentration.Lieb.SquareRoot
import all MatrixConcentration.Lieb.Theorem
import all MatrixConcentration.Lieb.TraceInequalities
import all SparseRandomGraphs.Solution

/-!
# Axiom audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

Checks every declaration of the library and of the Solutions in `palomar/`, including private and
auxiliary ones: the run fails if one depends on an axiom other than Lean's standard `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` shows up as the axiom `sorryAx`, and fails the run
too (`allowSorry := false`); with `allowSorry := true`, for work in progress, the declarations that
depend on `sorryAx` are listed instead. (The Challenges in `palomar/`, whose theorems are stated
with `sorry`, are not imported.) Prints the axioms on which the theorems of the Solutions depend.
-/

open Lean Elab Command

namespace Audit

/-- Whether declarations may still depend on `sorryAx`. -/
meta def allowSorry : Bool := false

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The theorems of the Challenges in `palomar/`, as proved in the Solutions. -/
meta def solutionResults : List Name :=
  [``MatrixBernsteinChallenge.isGreatest_lambdaMax,
   ``MatrixBernsteinChallenge.isLeast_lambdaMin,
   ``MatrixBernsteinChallenge.cfc_exp_eq_exp,
   ``MatrixBernsteinChallenge.exp_cfc_log,
   ``MatrixBernsteinChallenge.expect_eq_integral,
   ``MatrixBernsteinChallenge.lieb,
   ``MatrixBernsteinChallenge.master_tail_max,
   ``MatrixBernsteinChallenge.master_tail_min,
   ``MatrixBernsteinChallenge.master_integral_max,
   ``MatrixBernsteinChallenge.master_integral_min,
   ``MatrixBernsteinChallenge.bernstein_tail,
   ``MatrixBernsteinChallenge.bernstein_integral,
   ``MatrixBernsteinChallenge.bernstein_tail_real,
   ``SparseRandomGraphsChallenge.expect_eq_prob,
   ``SparseRandomGraphsChallenge.restrict_eq_mul,
   ``SparseRandomGraphsChallenge.feigeOfek,
   ``SparseRandomGraphsChallenge.feigeOfek_trimmed]

/-- Whether `m` is a module of the library or a Solution of `palomar/`. -/
meta def isLibraryModule (m : Name) : Bool :=
  [`MatrixConcentration, `MatrixBernstein, `SparseRandomGraphs].any (·.isPrefixOf m)

/-- The constants declared in the library and in the Solutions. -/
meta def libraryConstants (env : Environment) : Array Name := Id.run do
  let mut s : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.push c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let mut rows : Array String := #[]
  for n in solutionResults do
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push s!"{n}: {axs.toList}"
  logInfo ("\n".intercalate rows.toList)
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  let mut sorries : Array Name := #[]
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    let other := axs.filter (!standardAxioms.contains ·)
    if other.isEmpty then continue
    if other.all (· == ``sorryAx) then
      unless c.isInternal do sorries := sorries.push c
    else
      bad := bad.push c
  let sorted := sorries.qsort (·.toString < ·.toString)
  logInfo (s!"Checked {library.size} declarations of the library and the Solutions.\n" ++
    s!"{sorted.size} public declarations depend on `sorryAx`:\n" ++
    "\n".intercalate (sorted.toList.map toString))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"
  if !allowSorry && !sorries.isEmpty then
    throwError m!"declarations depend on `sorryAx`: {sorted}"

end Audit

#audit
