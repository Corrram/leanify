import GapTypeEnrichedYonedaRepresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTypeEnrichedYonedaRepresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTypeEnrichedYonedaRepresentations "article.tex" using GapTypeEnrichedYonedaRepresentations.Proofs
