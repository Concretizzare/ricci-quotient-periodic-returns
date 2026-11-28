# Periodic returns for the Ricci quotient

The two trajectory questions in [Ali Taghavi’s MathOverflow post](https://mathoverflow.net/questions/473763/hamiltonian-approach-to-einstein-manifold-theory) concern the Ricci quotient on the tangent bundle with the zero section removed. The metric identifies this domain with the punctured cotangent bundle and pulls back its canonical symplectic form.

- For a connected smooth Riemannian manifold without boundary, every initial point is stationary or lies on a returning orbit if and only if the metric is Einstein. See Taghavi.Solution.periodic_iff_einstein and Taghavi.Solution.no_periodic_example.
- The round product on S² × S¹ has global solutions and confines every trajectory to a compact subset of the phase space. The underlying manifold admits no Einstein metric. See Taghavi.Solution.compact_confinement and Taghavi.Solution.noEinsteinSphereCircle.

The manuscript gives the proofs in ordinary mathematical language and a calculation of the critical points. The two trajectory results are formalized in Lean.

## Check the Lean proof

Use Lean 4.35.0-rc3 through Elan. Lake resolves the revisions pinned in lake-manifest.json. DifferentialGeometry v0.1.5 supplies the comparison geometry and covering theorems. The initial build compiles those dependencies.

```sh
lake build +Taghavi.Solution:olean
lake env lean --trust=0 Verify.lean
```

The audit displays the four declarations and their axiom dependencies.

## Contributors and licenses

Davide Colleluori led the project and manuscript preparation. Davide Colleluori and Luca Franchi identified the problem and directed the investigation. OpenAI models and Claude (Anthropic) contributed to the mathematical work and Lean development. OpenAI models drafted the manuscript and integrated the final proofs.

The Lean source is available under Apache 2.0. The manuscript is available under CC BY 4.0. The GitHub release includes the PDF, TeX source and manuscript license.
