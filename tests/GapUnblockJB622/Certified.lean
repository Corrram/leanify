import GapUnblockJB622.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB622.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB622 "article.tex" using GapUnblockJB622.Proofs
