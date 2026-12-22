import GapUnblockJB449.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB449.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB449 "article.tex" using GapUnblockJB449.Proofs
