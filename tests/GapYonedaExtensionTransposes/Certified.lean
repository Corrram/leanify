import GapYonedaExtensionTransposes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaExtensionTransposes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaExtensionTransposes "article.tex" using GapYonedaExtensionTransposes.Proofs
