import GapMulExtensionCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMulExtensionCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMulExtensionCoordinates "article.tex" using GapMulExtensionCoordinates.Proofs
