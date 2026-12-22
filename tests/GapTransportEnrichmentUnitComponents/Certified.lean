import GapTransportEnrichmentUnitComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTransportEnrichmentUnitComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTransportEnrichmentUnitComponents "article.tex" using GapTransportEnrichmentUnitComponents.Proofs
