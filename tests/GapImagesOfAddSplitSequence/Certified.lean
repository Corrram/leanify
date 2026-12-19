import GapImagesOfAddSplitSequence.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfAddSplitSequence.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfAddSplitSequence "article.tex" using GapImagesOfAddSplitSequence.Proofs
