import GapUnblockJB126.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB126.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB126 "article.tex" using GapUnblockJB126.Proofs
