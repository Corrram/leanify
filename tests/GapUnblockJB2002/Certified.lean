import GapUnblockJB2002.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2002.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2002 "article.tex" using GapUnblockJB2002.Proofs
