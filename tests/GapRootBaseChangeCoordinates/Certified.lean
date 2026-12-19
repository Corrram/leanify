import GapRootBaseChangeCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRootBaseChangeCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRootBaseChangeCoordinates "article.tex" using GapRootBaseChangeCoordinates.Proofs
