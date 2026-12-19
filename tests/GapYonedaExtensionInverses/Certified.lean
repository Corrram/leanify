import GapYonedaExtensionInverses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaExtensionInverses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaExtensionInverses "article.tex" using GapYonedaExtensionInverses.Proofs
