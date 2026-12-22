import GapImagesOfLieBracketAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfLieBracketAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfLieBracketAssembly "article.tex" using GapImagesOfLieBracketAssembly.Proofs
