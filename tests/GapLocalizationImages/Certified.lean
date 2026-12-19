import GapLocalizationImages.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizationImages.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizationImages "article.tex" using GapLocalizationImages.Proofs
