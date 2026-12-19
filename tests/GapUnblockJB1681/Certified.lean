import GapUnblockJB1681.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1681.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1681 "article.tex" using GapUnblockJB1681.Proofs
