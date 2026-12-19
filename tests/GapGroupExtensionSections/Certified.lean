import GapGroupExtensionSections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupExtensionSections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupExtensionSections "article.tex" using GapGroupExtensionSections.Proofs
