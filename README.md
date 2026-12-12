# M4 Cost Function — rotation candidate V5

**NEW CANDIDATE, NOT A NEW AUDITED RELEASE.** Extract into a new folder. The V4 archive and historical evidence are preserved. The nine trained coefficients, crawling and aerial equations, output batch format and original Dafny kernel are unchanged. This candidate introduces a tenth, explicitly configured, non-learned coefficient for in-place rotation. It does not modify the Graph Generation, Weighted Graph, Global Planner or ROS wrapper implementations.

## Rotation policy

`C_rotate = k_rot * total_abs_yaw_change_rad`, where `k_rot > 0` is a fixed normalized cost per radian for the lifetime of a service instance. A turn twice as large costs twice as much. Clockwise and anticlockwise turns of the same angular travel have equal costs. No fixed per-edge surcharge: subdivision of the same turn does not add cost. Curved crawling continues to be charged by its existing distance/elevation equation, without an extra turning penalty.

**UNCALIBRATED ROTATION COEFFICIENT.** The robot's in-place turning ability and relative energy/time cost are not yet measured. A universal value cannot be inferred from the nine original weights. The coefficient has no implicit default; choose and record an explicit provisional value for simulation, then calibrate on the actual robot. No new runtime learning, hardware dependency or external measurement query is introduced. A test value of 0.5 cost units/rad is used only for regression tests; it is not a recommended physical calibration. Positive linear angular cost is preferred to a constant epsilon or per-edge surcharge because the latter distort angle comparisons or penalize subdivision. Using measured motion effort is deferred until hardware is available. No source evidence supports a separate learned rotation coefficient today.

## Input and output contract

Graph Generation's existing signed `turn_rad` must be converted to the existing canonical `features.total_abs_yaw_change_rad = abs(turn_rad)` for a single signed turn. For a multi-part rotation supply total absolute angular travel, not net heading change or a shortest-angle reconstruction. This field is mandatory only for `ROTATE`, with finite strictly positive value in radians. All four translation aggregates must be zero for a stationary turn. If optional geometry is supplied, XYZ must remain unchanged. Graph Generation certifies the actual angular path, endpoints, heading and swept-volume feasibility; the cost adapter does not independently certify angular trajectory or collision safety. Retain the signed angle for Local Planner execution. Existing node/edge identities, graph revisions and lifecycle controls remain unchanged; see `provenance/V4_README.md` for the full baseline protocol. Its zero-rotation statements are historical, superseded here.

Every published nominal weight must now be finite and strictly positive. Zero-length crawling and malformed, unconfigured, overflowing or underflow-to-zero rotations are withdrawn. Conservative lower bounds can still round down to zero at extreme subnormal scales; they are not the nominal weight. A change in rotation angle invalidates the old cost dependency. Equal angular travel shares a cached calculation. A coefficient change requires a new instance and coordinated full weight replacement before movement resumes; never mutate it during a mission.

## Run

- `python verify_release.py --identity-only` checks candidate source identity.
- `python verify_release.py` runs the candidate Python regressions.
- `python check_math.py` runs original arithmetic checks and additional exact-real rotation checks.
- `RUN_FINAL_VERIFICATION.cmd` verifies/builds the original unchanged Dafny kernel and runs all candidate regression tests through the compiled backend (requires Dafny on Windows).
- To launch the service with a test-only coefficient: `python run_costfunction.py --backend dafny --rotation-cost-per-rad 0.5`. The library equivalent is `CostFunction(kernel=DafnyKernel(), rotation_cost_per_rad=0.5)`. Use your explicitly selected coefficient instead. Missing coefficient allows normal non-rotation processing but withdraws any rotation edge. Never publish a zero rotation cost as a fallback.

The extra angle term is computed using the existing verified integer pricing kernel with an equivalent normalized flat-crawl length, exploiting the exactly-one base coefficient. The kernel source is byte-identical to V4; the adapter is modified and not formally verified. Rotation formula positivity, monotonicity and subdivision additivity are checked symbolically. Existing V4 validation packages that expect free rotations must be updated before reuse, not treated as passing candidate evidence.

## Integration boundary and safety

The existing integrated archive's adapter omitted angular travel and used direct Python pricing. Do not copy its zero-cost rotation mapping. Restore/use the revision-aware cost interface, supply the angle and explicitly configured coefficient, and validate the actual compiled backend. The original weighted graph output protocol is unchanged. The Global Planner must be tested on positive rotation costs, including route preferences, both directions, failed movement and revised weights. Recompare F/I/A after this cost change: earlier rankings were based on free rotations and are not final evidence for this model. Use identical observation conditions and operation counts, not timer-based selection.

In-place rotation remains a provisional kinematic capability; Motion Control may reject or stop an unsupported turn. Graph Generation must still validate swept-volume feasibility with compatible current inputs; stopping at execution is not a substitute for this. A failed turn is not progress; invalidate or suspend the affected edge until verified again, use confirmed pose and replan. Never retry an unverified failed turn indefinitely. Physical rotation validation and calibration, compiled candidate execution, end-to-end integration, Jetson validation and acceptance of the additional angle requirement by the graph team remain open. No hardware safety claim is made.

## Executed candidate evidence
Python regression suite: 41/41 passed, including 200,000-edge recovery with zero incorrect weights. Z3: 20/20 counterexample queries UNSAT (17 original, three rotation properties). Source identity passed. The original Dafny kernel SHA256 is unchanged: `27047ef3fc742ad57dc59f40081237c119b110c9ddc907f5e9fa67f796e76f3e`. Dafny is unavailable here; candidate compiled execution has not been run.
