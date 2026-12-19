import GapRestrictedYonedaPresheafMappings.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictedYonedaPresheafMappings.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictedYonedaPresheafMappings "article.tex" using GapRestrictedYonedaPresheafMappings.Proofs
