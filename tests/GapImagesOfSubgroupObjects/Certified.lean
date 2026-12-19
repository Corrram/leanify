import GapImagesOfSubgroupObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfSubgroupObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfSubgroupObjects "article.tex" using GapImagesOfSubgroupObjects.Proofs
