import GapRestrictedSlicePullbackComposites.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictedSlicePullbackComposites.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictedSlicePullbackComposites "article.tex" using GapRestrictedSlicePullbackComposites.Proofs
