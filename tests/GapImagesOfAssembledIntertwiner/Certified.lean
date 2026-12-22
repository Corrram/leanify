import GapImagesOfAssembledIntertwiner.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfAssembledIntertwiner.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfAssembledIntertwiner "article.tex" using GapImagesOfAssembledIntertwiner.Proofs
