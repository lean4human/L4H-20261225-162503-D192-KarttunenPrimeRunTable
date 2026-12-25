# Initial prime run lengths for a quadratic iteration

## Original statement

For a nonnegative integer $n$, start with $x_0=n$. At each step compute
$$x_{j+1}=\frac{x_j^2+x_j+1}{3}.$$
Stop at the first result that is not an integer prime, including any nonintegral result. The starting value is never tested. Write $a(n)=k$ if $x_1,\ldots,x_k$ are prime and $x_{k+1}$ fails the test.

The values for $0\le n\le105$ are as follows.

$(a(0),\ldots,a(9))=(0,0,0,0,4,0,0,3,0,0)$  
$(a(10),\ldots,a(19))=(1,0,0,1,0,0,0,0,0,2)$  
$(a(20),\ldots,a(29))=(0,0,0,0,0,0,0,0,3,0)$  
$(a(30),\ldots,a(39))=(0,1,0,0,1,0,0,0,0,0)$  
$(a(40),\ldots,a(49))=(1,0,0,1,0,0,0,0,0,0)$  
$(a(50),\ldots,a(59))=(0,0,1,0,0,0,0,0,0,0)$  
$(a(60),\ldots,a(69))=(0,0,0,0,0,0,0,0,0,0)$  
$(a(70),\ldots,a(79))=(2,0,0,1,0,0,1,0,0,0)$  
$(a(80),\ldots,a(89))=(0,0,1,0,0,2,0,0,0,0)$  
$(a(90),\ldots,a(99))=(0,1,0,0,0,0,0,3,0,0)$  
$(a(100),\ldots,a(105))=(0,0,0,1,0,0)$

## Source or original work

Antti Karttunen supplied the sequence and the table beginning at zero. Paolo Xausa contributed a separate implementation.

## Definitions and assumptions

Here $a(n)=0$ means the first test fails. An infinite run gives no finite value of $a(n)$. No assumption of termination at every input is needed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Prime run lengths in a quadratic iteration by Karttunen and Xausa

https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A401/A401383.seq

Paper 6b2e656f2bb559634f695bfa / 6 / root

SHA-256: f3172832e4bf8703ae263e4b67a37f682291855c6a045879e188d76716513e9d

Antti Karttunen, OEIS A401383, revision twenty seven, lines two through five, complete initial data and rule. The offset is on line twenty.

%S A401383 0,0,0,0,4,0,0,3,0,0,1,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,1,0,0,
%T A401383 1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
%U A401383 0,0,2,0,0,1,0,0,1,0,0,0,0,0,1,0,0,2,0,0,0,0,0,1,0,0,0,0,0,3,0,0,0,0,0,1,0,0
%N A401383 a(n) is one less than the number of iterations of map n -> (n^2 + n + 1)/3 needed until a number that is not a prime is encountered, with at least one iteration always performed.
