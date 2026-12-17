import GapUnblockJB196.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB196.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB196 "article.tex" using GapUnblockJB196.Proofs
