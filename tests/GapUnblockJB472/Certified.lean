import GapUnblockJB472.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB472.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB472 "article.tex" using GapUnblockJB472.Proofs
