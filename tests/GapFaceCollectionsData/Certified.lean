import GapFaceCollectionsData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFaceCollectionsData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFaceCollectionsData "article.tex" using GapFaceCollectionsData.Proofs
