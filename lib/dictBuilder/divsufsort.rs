use alloc::vec;
use core::cmp::Ordering;

const ALPHABET_SIZE: i32 = 256;
const BUCKET_A_SIZE: i32 = 256;
const BUCKET_B_SIZE: i32 = ALPHABET_SIZE * ALPHABET_SIZE;

fn sort_typeBstar(
    T: &[u8],
    SA: &mut [i32],
    bucket_A: &mut [i32],
    bucket_B: &mut [i32],
    n: i32,
    _openMP: bool,
) -> i32 {
    let mut t: i32;
    let mut c1: i32;

    let mut i = n - 1;
    let mut m = n;
    let mut c0 = T[(n - 1) as usize] as i32;
    while 0 <= i {
        loop {
            c1 = c0;
            bucket_A[c1 as usize] += 1;
            i -= 1;
            if !(0 <= i && {
                c0 = T[i as usize] as i32;
                c0 >= c1
            }) {
                break;
            }
        }
        if 0 <= i {
            bucket_B[(c0 << 8 | c1) as usize] += 1;
            m -= 1;
            SA[m as usize] = i;
            i -= 1;
            c1 = c0;
            while 0 <= i && {
                c0 = T[i as usize] as i32;
                c0 <= c1
            } {
                bucket_B[(c1 << 8 | c0) as usize] += 1;
                i -= 1;
                c1 = c0;
            }
        }
    }
    m = n - m;
    i = 0;
    let mut j = 0;
    for c0 in 0..ALPHABET_SIZE {
        t = i + bucket_A[c0 as usize];
        bucket_A[c0 as usize] = i + j;
        i = t + bucket_B[(c0 << 8 | c0) as usize];
        for c1 in c0 + 1..ALPHABET_SIZE {
            j += bucket_B[(c0 << 8 | c1) as usize];
            bucket_B[(c0 << 8 | c1) as usize] = j;
            i += bucket_B[(c1 << 8 | c0) as usize];
        }
    }

    if 0 < m {
        let PAb = n - m;
        let ISAb = m;
        for i in (0..m - 1).rev() {
            t = SA[(PAb + i) as usize];
            c0 = T[t as usize] as i32;
            c1 = T[(t + 1) as usize] as i32;
            let fresh189 = &mut (bucket_B[(c0 << 8 | c1) as usize]);
            *fresh189 -= 1;
            SA[*fresh189 as usize] = i;
        }
        t = SA[(PAb + (m - 1)) as usize];
        c0 = T[t as usize] as i32;
        c1 = T[(t + 1) as usize] as i32;
        let fresh190 = &mut (bucket_B[(c0 << 8 | c1) as usize]);
        *fresh190 -= 1;
        SA[*fresh190 as usize] = m - 1;
        c0 = ALPHABET_SIZE - 2;
        j = m;
        while 0 < j {
            for c1 in (c0 + 1..ALPHABET_SIZE).rev() {
                i = bucket_B[(c0 << 8 | c1) as usize];
                if 1 < j - i {
                    let Ok([i_to_j, PAb]) = ({
                        let i = i as usize;
                        let j = j as usize;
                        let PAb = PAb as usize;
                        SA.get_disjoint_mut([i..j, PAb..SA.len()])
                    }) else {
                        panic!();
                    };

                    sssort(T, PAb, i_to_j, 2);
                }
                j = i;
            }
            c0 -= 1;
        }
        i = m - 1;
        while 0 <= i {
            if 0 <= SA[i as usize] {
                j = i;
                loop {
                    SA[(ISAb + SA[i as usize]) as usize] = i;
                    i -= 1;
                    if !(0 <= i && 0 <= SA[i as usize]) {
                        break;
                    }
                }
                SA[(i + 1) as usize] = i - j;
                if i <= 0 {
                    break;
                }
            }
            j = i;
            loop {
                SA[i as usize] = !SA[i as usize];
                SA[(ISAb + SA[i as usize]) as usize] = j;
                i -= 1;
                if SA[i as usize] >= 0 {
                    break;
                }
            }
            SA[(ISAb + SA[i as usize]) as usize] = j;
            i -= 1;
        }

        let (SA_m, rest) = SA.split_at_mut(m as usize);
        trsort(SA_m, &mut rest[..m as usize]);

        i = n - 1;
        j = m;
        c0 = T[(n - 1) as usize] as i32;
        while 0 <= i {
            i -= 1;
            c1 = c0;
            while 0 <= i && {
                c0 = T[i as usize] as i32;
                c0 >= c1
            } {
                i -= 1;
                c1 = c0;
            }
            if 0 <= i {
                t = i;
                i -= 1;
                c1 = c0;
                while 0 <= i && {
                    c0 = T[i as usize] as i32;
                    c0 <= c1
                } {
                    i -= 1;
                    c1 = c0;
                }
                j -= 1;
                SA[SA[(ISAb + j) as usize] as usize] = if t == 0 || 1 < t - i { t } else { !t };
            }
        }
        bucket_B[(((256 - 1) << 8) | (256 - 1)) as usize] = n;
        let mut k = m - 1;
        for c0 in (0..ALPHABET_SIZE - 1).rev() {
            i = bucket_A[(c0 + 1) as usize] - 1;
            for c1 in (c0 + 1..ALPHABET_SIZE).rev() {
                t = i - bucket_B[(c1 << 8 | c0) as usize];
                bucket_B[(c1 << 8 | c0) as usize] = i;
                i = t;
                j = bucket_B[(c0 << 8 | c1) as usize];
                while j <= k {
                    SA[i as usize] = SA[k as usize];
                    i -= 1;
                    k -= 1;
                }
            }
            bucket_B[((c0 << 8) | (c0 + 1)) as usize] = i - bucket_B[(c0 << 8 | c0) as usize] + 1;
            bucket_B[(c0 << 8 | c0) as usize] = i;
        }
    }
    m
}

fn construct_SA(
    T: &[u8],
    SA: &mut [i32],
    bucket_A: &mut [i32],
    bucket_B: &mut [i32],
    n: i32,
    m: i32,
) {
    let mut s: i32;
    let mut c0: i32;
    let mut c2: i32;
    if 0 < m {
        for c1 in (0..ALPHABET_SIZE - 1).rev() {
            let mut k = i32::MIN;
            let i = bucket_B[((c1 << 8) | (c1 + 1)) as usize];
            c2 = -1;
            for j in (i..bucket_A[(c1 + 1) as usize]).rev() {
                s = SA[j as usize];
                if 0 < s {
                    assert_eq!(T[s as usize] as i32, c1);
                    assert!((s + 1) < n && T[s as usize] as i32 <= T[(s + 1) as usize] as i32);
                    assert!(T[(s - 1) as usize] as i32 <= T[s as usize] as i32);
                    SA[j as usize] = !s;
                    s -= 1;
                    c0 = T[s as usize] as i32;
                    if 0 < s && T[(s - 1) as usize] as i32 > c0 {
                        s = !s;
                    }
                    if c0 != c2 {
                        if 0 <= c2 {
                            bucket_B[(c1 << 8 | c2) as usize] = k;
                        }
                        c2 = c0;
                        k = bucket_B[(c1 << 8 | c2) as usize];
                    }
                    assert!(k < j);
                    assert_ne!(k, i32::MIN);
                    SA[k as usize] = s;
                    k -= 1;
                } else {
                    assert!(s == 0 && T[s as usize] as i32 == c1 || s < 0);
                    SA[j as usize] = !s;
                }
            }
        }
    }
    c2 = T[(n - 1) as usize] as i32;

    let mut k = bucket_A[c2 as usize] as usize;
    SA[k] = if (T[(n - 2) as usize] as i32) < c2 {
        !(n - 1)
    } else {
        n - 1
    };
    k += 1;

    for i in 0..n as usize {
        s = SA[i];
        if 0 < s {
            assert!(T[(s - 1) as usize] as i32 >= T[s as usize] as i32);
            s -= 1;
            c0 = T[s as usize] as i32;
            if s == 0 || (T[(s - 1) as usize] as i32) < c0 {
                s = !s;
            }
            if c0 != c2 {
                bucket_A[c2 as usize] = k as i32;
                c2 = c0;
                k = bucket_A[c2 as usize] as usize;
            }
            assert!(i < k);
            SA[k] = s;
            k += 1;
        } else {
            assert!(s < 0);
            SA[i] = !s;
        }
    }
}

pub(super) fn divsufsort(T: &[u8], SA: &mut [i32], openMP: bool) -> i32 {
    assert_eq!(T.len(), SA.len());
    let n = T.len();

    if n == 0 {
        return 0;
    } else if n == 1 {
        SA[0] = 0;
        return 0;
    } else if n == 2 {
        let m = ((T[0] as i32) < T[1] as i32) as i32;
        SA[(m ^ 1) as usize] = 0;
        SA[m as usize] = 1;
        return 0;
    }

    let mut bucket_A = vec![0i32; BUCKET_A_SIZE as usize];
    let mut bucket_B = vec![0i32; BUCKET_B_SIZE as usize];

    let m = sort_typeBstar(T, SA, &mut bucket_A, &mut bucket_B, n as _, openMP);
    construct_SA(T, SA, &mut bucket_A, &mut bucket_B, n as _, m);

    0
}

/// Sort the type B* substrings in `slice`. In each group of equal substrings, all but the first are
/// stored inverted.
fn sssort(T: &[u8], PA: &[i32], slice: &mut [i32], depth: usize) {
    // A substring ends two bytes after the start of the next one, and the last one ends with `T`.
    let substring = |r: i32| {
        let r = r as usize;
        let end = PA.get(r + 1).map_or(T.len(), |&next| next as usize + 2);
        &T[PA[r] as usize + depth..end]
    };

    // The last suffix is a prefix of any suffix it ties with, so it sorts first.
    let is_not_last = |r: i32| r as usize + 1 != PA.len();

    let compare = |a: i32, b: i32| {
        substring(a)
            .cmp(substring(b))
            .then_with(|| is_not_last(a).cmp(&is_not_last(b)))
    };

    slice.sort_unstable_by(|&a, &b| compare(a, b));

    for i in (1..slice.len()).rev() {
        if compare(slice[i - 1], slice[i]) == Ordering::Equal {
            slice[i] = !slice[i];
        }
    }
}

/// Order the type B* suffixes whose substrings are equal, by prefix doubling (Larsson-Sadakane).
///
/// `ISA` maps a suffix to its rank, which is the index in `SA` of the last member of its group. A
/// run of `len` sorted suffixes in `SA` is stored as `-len` at its start.
fn trsort(SA: &mut [i32], ISA: &mut [i32]) {
    let m = SA.len();
    let mut depth = 1;

    while SA[0] != -(m as i32) {
        let mut sorted = 0;
        let mut i = 0;

        while i < m {
            if SA[i] < 0 {
                let len = -SA[i] as usize;
                sorted += len;
                i += len;
                continue;
            }

            if sorted > 0 {
                SA[i - sorted] = -(sorted as i32);
                sorted = 0;
            }

            let end = ISA[SA[i] as usize] as usize + 1;
            let group = &mut SA[i..end];
            let key = |r: i32| ISA[r as usize + depth];
            group.sort_unstable_by_key(|&r| key(r));

            // The keys can be ranks of this same group, so find all new groups before changing any.
            for j in (1..group.len()).rev() {
                if key(group[j - 1]) == key(group[j]) {
                    group[j] = !group[j];
                }
            }

            while i < end {
                let start = i;
                i += 1;
                while i < end && SA[i] < 0 {
                    SA[i] = !SA[i];
                    i += 1;
                }
                for &r in &SA[start..i] {
                    ISA[r as usize] = i as i32 - 1;
                }
                if i - start == 1 {
                    SA[start] = -1;
                    sorted += 1;
                } else {
                    if sorted > 0 {
                        SA[start - sorted] = -(sorted as i32);
                    }
                    sorted = 0;
                }
            }
        }

        if sorted > 0 {
            SA[m - sorted] = -(sorted as i32);
        }

        depth *= 2;
    }
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn basic() {
        let input = &[
            254u8, 255, 254, 255, 254, 255, 254, 255, 254, 255, 254, 255, 254, 255, 254, 255, 254,
            255, 254, 255, 254, 37, 0,
        ];
        let mut output = vec![0i32; input.len()];

        divsufsort(input, &mut output, false);
    }

    fn check(input: &[u8]) {
        let mut output = vec![0i32; input.len()];
        divsufsort(input, &mut output, false);

        let mut expected: Vec<i32> = (0..input.len() as i32).collect();
        expected.sort_by_key(|&i| &input[i as usize..]);
        assert_eq!(output, expected, "{input:?}");
    }

    #[test]
    fn all_short_inputs() {
        for len in 3..=10 {
            for mut code in 0..3u32.pow(len) {
                let mut input = [0u8; 10];
                for byte in &mut input[..len as usize] {
                    *byte = (code % 3) as u8;
                    code /= 3;
                }
                check(&input[..len as usize]);
            }
        }
    }

    #[test]
    fn repetitive() {
        let mut state = 1u32;
        for period in 1..60 {
            let mut unit = vec![0u8; period];
            for byte in &mut unit {
                state = state.wrapping_mul(1103515245).wrapping_add(12345);
                *byte = (state >> 16) as u8 % 4;
            }

            let mut input: Vec<u8> = unit.iter().copied().cycle().take(700).collect();
            check(&input);

            input[350] = 5;
            check(&input);
        }
    }

    // Takes minutes when whole suffixes are compared.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn long_repeat() {
        let input = b"ab".repeat(1 << 18);
        let mut output = vec![0i32; input.len()];
        divsufsort(&input, &mut output, false);

        let n = input.len() as i32;
        let expected = (0..n).step_by(2).rev().chain((1..n).step_by(2).rev());
        assert!(output.into_iter().eq(expected));
    }
}
