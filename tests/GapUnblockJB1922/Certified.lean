import GapUnblockJB1922.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1922.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1922 "article.tex" using GapUnblockJB1922.Proofs
