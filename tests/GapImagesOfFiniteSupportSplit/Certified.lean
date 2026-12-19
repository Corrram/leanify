import GapImagesOfFiniteSupportSplit.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfFiniteSupportSplit.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfFiniteSupportSplit "article.tex" using GapImagesOfFiniteSupportSplit.Proofs
