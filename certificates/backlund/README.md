# `certificates/backlund/`

Backlund/Turing finite-band and zero-counting certificate data.

## Contents

This directory should contain source data for finite-band checks, endpoint counts, Turing slabs, and related Platt/Trudgian or HSW verification artifacts.

## Required provenance

Every certificate file should document:

- source script or paper;
- parameter range;
- endpoint convention;
- precision;
- whether counts are cumulative or slab-local;
- corresponding Lean wrapper declaration.

## Do not

Do not put Lean proofs here. Put Lean wrappers in `RiemannHypothesis/ZeroCounting`.
